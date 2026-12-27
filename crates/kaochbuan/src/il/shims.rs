//! Bodies that Rust does not describe in a source: drop glue, closure calls, `derive`.
use hir_def::{AdtId, CallableDefId, FunctionId, VariantId, expr_store::ExpressionStore};
use hir_ty::{
    InferenceResult,
    next_solver::{GenericArgs, Ty, TyKind},
};
use rustc_type_ir::{
    ClosureKind,
    inherent::{GenericArgs as _, IntoKind, Ty as _},
};

use crate::{
    Res, bail,
    il::{
        ty::{Cx, name},
        *,
    },
};

struct B<'a, 'db> {
    cx: &'a Cx<'db>,
    b: Body<'db>,
}

impl<'db> B<'_, 'db> {
    fn local(&mut self, t: Ty<'db>) -> Local {
        self.b.locals.push(t);
        self.b.locals.len() as Local - 1
    }
    fn block(&mut self, stmts: Vec<Stmt<'db>>, term: Term<'db>) -> Block {
        self.b.blocks.push(Bb { stmts, term });
        self.b.blocks.len() as Block - 1
    }
    fn call(
        &mut self,
        func: Callee<'db>,
        args: Vec<Operand<'db>>,
        dest: Place,
        target: Block,
        unwind: Option<Block>,
    ) -> Block {
        self.block(vec![], Term::Call { func, args, dest, target, unwind, at: None })
    }
    /// `f(&p)` then `target`.
    fn call_ref(
        &mut self,
        func: Callee<'db>,
        p: &Place,
        ty: Ty<'db>,
        more: Vec<Operand<'db>>,
        dest: Place,
        target: Block,
        unwind: Option<Block>,
    ) -> Block {
        let r = self.local(self.cx.mk_ref(ty));
        let mut args = vec![Operand::Copy(r.into())];
        args.extend(more);
        self.block(vec![set(r, Rvalue::Addr(p.clone()))], Term::Call { func, args, dest, target, unwind, at: None })
    }
    fn ladder(&mut self, parts: &[Place], target: Block, pad: Option<Block>) -> Block {
        let (mut next, mut pad) = (target, pad);
        for p in parts.iter().rev() {
            next = self.block(vec![], Term::Drop { place: p.clone(), target: next, unwind: pad });
            if let Some(u) = pad {
                pad = Some(self.block(vec![], Term::Drop { place: p.clone(), target: u, unwind: None }));
            }
        }
        next
    }
    fn lt_loop(&mut self, i: Local, n: Local, p: &Place, done: Block, unwind: Option<Block>) -> Block {
        let (ut, bt) = (Ty::new_usize(self.cx.it()), Ty::new_bool(self.cx.it()));
        let (cur, c) = (self.local(ut), self.local(bt));
        let head = self.block(
            vec![set(c, Rvalue::Bin(Bin::Lt, Operand::Copy(i.into()), Operand::Copy(n.into())))],
            Term::Unreachable,
        );
        let body = self.block(
            vec![
                set(cur, Rvalue::Use(Operand::Copy(i.into()))),
                set(i, Rvalue::Bin(Bin::Add, Operand::Copy(i.into()), Operand::Const(Const::Bits(1), ut))),
            ],
            Term::Drop { place: p.then(Proj::Index(cur)), target: head, unwind },
        );
        self.b.blocks[head as usize].term =
            Term::Switch { op: Operand::Copy(c.into()), cases: vec![(0, done)], other: body };
        head
    }
}

fn set<'db>(l: impl Into<Place>, rv: Rvalue<'db>) -> Stmt<'db> {
    Stmt { dest: l.into(), rv }
}

fn variants<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<Vec<(Option<u32>, Option<VariantId>, u32)>> {
    Ok(match t.kind() {
        TyKind::Adt(a, _) => match a.def_id() {
            AdtId::EnumId(e) => (0..e.enum_variants(cx.db).variants.len() as u32)
                .map(|v| {
                    let id = cx.variant(a.def_id(), Some(v))?;
                    Ok((Some(v), Some(id), cx.field_count(id)))
                })
                .collect::<Res<_>>()?,
            _ => {
                let id = cx.variant(a.def_id(), None)?;
                vec![(None, Some(id), cx.field_count(id))]
            }
        },
        TyKind::Tuple(ts) => vec![(None, None, ts.len() as u32)],
        TyKind::Closure(_, a) => vec![(None, None, a.as_closure().upvar_tys().len() as u32)],
        TyKind::CoroutineClosure(_, a) => vec![(None, None, a.as_coroutine_closure().upvar_tys().len() as u32)],
        k => bail!("struct of {k:?}"),
    })
}

/// Body of the instance, or `None` if it comes from a source.
pub fn body<'db>(cx: &Cx<'db>, inst: &Inst<'db>) -> Res<Option<Body<'db>>> {
    let new = |ret: Ty<'db>, args: &[Ty<'db>]| {
        let mut locals = vec![ret];
        locals.extend(args);
        // Block 0 is the entry: it is filled at the end.
        B {
            cx,
            b: Body {
                locals,
                args: args.len(),
                blocks: vec![Bb { stmts: vec![], term: Term::Unreachable }],
                same: vec![],
                keep: false,
            },
        }
    };
    let mut b;
    match *inst {
        Inst::Fn(..) | Inst::Closure(..) | Inst::Poll(..) | Inst::Const(..) | Inst::Static(_) | Inst::Inline(..) => {
            return Ok(None);
        }
        Inst::Ctor(v, ty) => {
            let TyKind::Adt(_, args) = ty.kind() else { bail!("constructor") };
            let n = cx.field_count(v);
            b = new(ty, &(0..n).map(|i| cx.field_of(v, i, args)).collect::<Vec<_>>());
            b.b.blocks[0] = Bb {
                stmts: vec![set(RET, Rvalue::Aggregate(Some(v), (1..=n).map(|l| Operand::Move(l.into())).collect()))],
                term: Term::Return,
            };
        }
        Inst::Drop(ty) if cx.needs_drop(ty) && coroutine::of(ty).is_some() => return Ok(None),
        Inst::Drop(ty) => {
            b = new(cx.unit(), &[cx.mk_ptr(ty)]);
            let p = Place::from(1).then(Proj::Deref);
            let done = b.block(vec![], Term::Return);
            let entry = if !cx.needs_drop(ty) {
                done
            } else {
                let resume = b.block(vec![], Term::Resume);
                let drop_impl =
                    cx.it().lang_items().Drop.and_then(|t| t.trait_items(cx.db).method_by_name(&name("drop")));
                match ty.kind() {
                    TyKind::Adt(a, args) => {
                        let user = |b: &mut B<'_, 'db>, target, unwind| -> Res<Block> {
                            let Some(f) = drop_impl else { bail!("Drop not found") };
                            let u = b.local(cx.unit());
                            Ok(b.call_ref(
                                Callee::Fn(f, GenericArgs::new_from_slice(&[ty.into()])),
                                &p,
                                ty,
                                vec![],
                                u.into(),
                                target,
                                unwind,
                            ))
                        };
                        if ty.is_box() {
                            // The content, then the memory.
                            let (free, pad) = (user(&mut b, done, Some(resume))?, user(&mut b, resume, None)?);
                            b.ladder(&[p.then(Proj::Deref)], free, Some(pad))
                        } else {
                            let _ = args;
                            let (mut cases, mut pads) = (vec![], vec![]);
                            if !matches!(a.def_id(), AdtId::UnionId(_)) {
                                for (v, _, n) in variants(cx, ty)? {
                                    let fs: Vec<Place> = (0..n).map(|i| p.then(Proj::Field(v, i))).collect();
                                    cases.push((v.unwrap_or(0) as u128, b.ladder(&fs, done, Some(resume))));
                                    pads.push((v.unwrap_or(0) as u128, b.ladder(&fs, resume, None)));
                                }
                            }
                            let pick = |cases: Vec<(u128, Block)>, other: Block, b: &mut B<'_, 'db>| match (
                                &cases[..],
                                a.def_id(),
                            ) {
                                ([], _) => other,
                                ([c], AdtId::StructId(_)) => c.1,
                                _ => {
                                    let t = b.local(Ty::new_usize(cx.it()));
                                    b.block(
                                        vec![set(t, Rvalue::Variant(p.clone()))],
                                        Term::Switch { op: Operand::Copy(t.into()), cases, other },
                                    )
                                }
                            };
                            let (fields, pad) = (pick(cases, done, &mut b), pick(pads, resume, &mut b));
                            if cx.db.destructor(a.def_id()).is_some() {
                                user(&mut b, fields, Some(pad))?
                            } else {
                                fields
                            }
                        }
                    }
                    TyKind::Tuple(_) | TyKind::Closure(..) | TyKind::CoroutineClosure(..) => {
                        let n = variants(cx, ty)?[0].2;
                        b.ladder(&(0..n).map(|i| p.then(Proj::Field(None, i))).collect::<Vec<_>>(), done, Some(resume))
                    }
                    TyKind::Array(..) | TyKind::Slice(_) => {
                        let ut = Ty::new_usize(cx.it());
                        let (i, n) = (b.local(ut), b.local(ut));
                        let pad = b.lt_loop(i, n, &p, resume, None);
                        let head = b.lt_loop(i, n, &p, done, Some(pad));
                        b.block(
                            vec![
                                set(i, Rvalue::Use(Operand::Const(Const::Bits(0), ut))),
                                set(n, Rvalue::Len(p.clone())),
                            ],
                            Term::Goto(head),
                        )
                    }
                    k => bail!("drop glue for {k:?}"),
                }
            };
            b.b.blocks[0].term = Term::Goto(entry);
        }
        Inst::CallShim { self_ty, args, ret, by_value } => {
            b = new(ret, &[if by_value { self_ty } else { cx.mk_ref(self_ty) }, args]);
            let TyKind::Tuple(ts) = args.kind() else { bail!("closure arguments") };
            let ops: Vec<Operand<'db>> =
                (0..ts.len() as u32).map(|i| Operand::Move(Place::from(2).then(Proj::Field(None, i)))).collect();
            let this = if by_value { Place::from(1) } else { Place::from(1).then(Proj::Deref) };
            let done = b.block(vec![], Term::Return);
            match self_ty.kind() {
                TyKind::FnDef(d, ga) => match d.0 {
                    CallableDefId::FunctionId(f) => {
                        b.b.blocks[0].term = Term::Call {
                            func: Callee::Fn(f, ga),
                            args: ops,
                            dest: RET.into(),
                            target: done,
                            unwind: None,
                            at: None,
                        }
                    }
                    CallableDefId::StructId(s) => {
                        b.b.blocks[0] =
                            Bb { stmts: vec![set(RET, Rvalue::Aggregate(Some(s.into()), ops))], term: Term::Return }
                    }
                    CallableDefId::EnumVariantId(v) => {
                        b.b.blocks[0] =
                            Bb { stmts: vec![set(RET, Rvalue::Aggregate(Some(v.into()), ops))], term: Term::Return }
                    }
                },
                TyKind::FnPtr(..) => {
                    b.b.blocks[0].term = Term::Call {
                        func: Callee::Ptr(Operand::Copy(this)),
                        args: ops,
                        dest: RET.into(),
                        target: done,
                        unwind: None,
                        at: None,
                    }
                }
                TyKind::Closure(id, a) => {
                    let func =
                        Callee::Inst(Inst::Closure(id.0, GenericArgs::new_from_slice(a.as_closure().parent_args())));
                    let mut all = vec![];
                    if a.as_closure().kind() == ClosureKind::FnOnce {
                        all.push(Operand::Move(1.into()));
                        all.extend(ops);
                        b.b.blocks[0].term =
                            Term::Call { func, args: all, dest: RET.into(), target: done, unwind: None, at: None };
                    } else if by_value {
                        // `call_once` on a closure that takes `&self`: it is dropped after the call.
                        let resume = b.block(vec![], Term::Resume);
                        let (after, pad) = (
                            b.block(vec![], Term::Drop { place: 1.into(), target: done, unwind: Some(resume) }),
                            b.block(vec![], Term::Drop { place: 1.into(), target: resume, unwind: None }),
                        );
                        let e = b.call_ref(func, &1.into(), self_ty, ops, RET.into(), after, Some(pad));
                        b.b.blocks[0].term = Term::Goto(e);
                    } else {
                        all.push(Operand::Copy(1.into()));
                        all.extend(ops);
                        b.b.blocks[0].term =
                            Term::Call { func, args: all, dest: RET.into(), target: done, unwind: None, at: None };
                    }
                }
                TyKind::CoroutineClosure(id, a) => {
                    // The call only creates the future: the parameters, then what its body takes from the closure.
                    let mut all = ops;
                    let mut stmts = vec![];
                    if by_value && a.as_coroutine_closure().kind() != ClosureKind::FnOnce {
                        all.extend(
                            (0..a.as_coroutine_closure().upvar_tys().len() as u32)
                                .map(|i| Operand::Move(this.then(Proj::Field(None, i)))),
                        );
                    } else {
                        let l = id.0.loc(cx.db);
                        let store = ExpressionStore::of(cx.db, l.owner.expression_store_owner(cx.db));
                        let (_, caps) = lower::async_captures(
                            store,
                            InferenceResult::of(cx.db, l.owner),
                            ExpressionStore::coroutine_for_closure(l.expr),
                        )?;
                        for (c, parent) in caps {
                            let Some((k, p, rest)) = parent else { continue };
                            let mut from = this.then(Proj::Field(None, k as u32));
                            if p.by_ref {
                                from.proj.push(Proj::Deref);
                            }
                            let whole = rest.is_empty();
                            from.proj.extend(rest);
                            if c.by_ref {
                                let t = from
                                    .proj
                                    .iter()
                                    .try_fold(b.b.locals[from.local as usize], |t, x| cx.proj_ty(t, x))?;
                                let r = b.local(cx.mk_ref(t));
                                stmts.push(set(r, Rvalue::Addr(from)));
                                all.push(Operand::Copy(r.into()));
                            } else {
                                if by_value && !p.by_ref && !whole {
                                    bail!("partially consumed async closure");
                                }
                                all.push(Operand::Move(from));
                            }
                        }
                    }
                    stmts.push(set(RET, Rvalue::Aggregate(None, all)));
                    b.b.blocks[0] = Bb { stmts, term: Term::Return };
                }
                k => bail!("call of {k:?}"),
            }
        }
        Inst::ClosurePtr(ty) => {
            let TyKind::Closure(id, a) = ty.kind() else { bail!("closure expected") };
            let sig = cx.open(a.as_closure().sig());
            let TyKind::Tuple(ts) = sig.inputs()[0].kind() else { bail!("closure signature") };
            b = new(sig.output(), ts.as_slice());
            let done = b.block(vec![], Term::Return);
            let this = b.local(ty);
            let ops = (1..=ts.len() as u32).map(|i| Operand::Move(i.into())).collect::<Vec<_>>();
            let func = Callee::Inst(Inst::Closure(id.0, GenericArgs::new_from_slice(a.as_closure().parent_args())));
            let e = if a.as_closure().kind() == ClosureKind::FnOnce {
                b.call(func, std::iter::once(Operand::Move(this.into())).chain(ops).collect(), RET.into(), done, None)
            } else {
                b.call_ref(func, &this.into(), ty, ops, RET.into(), done, None)
            };
            b.b.blocks[0].term = Term::Goto(e);
        }
        Inst::StartPanic => {
            let take = crate::front::find::trait_method(
                cx.db,
                base_db::LangCrateOrigin::Alloc,
                &["panicking", "PanicPayload"],
                "take_box",
            )
            .ok_or("PanicPayload not found")?;
            let sig =
                cx.db.callable_item_signature(CallableDefId::FunctionId(take)).instantiate_identity().skip_norm_wip();
            let object = cx.panic_payload().ok_or("type of PanicPayload")?;
            let any = cx.open(sig).output();
            b = new(Ty::new_uint(cx.it(), rustc_type_ir::UintTy::U32), &[cx.mk_ref(object)]);
            let payload = b.local(any);
            let raise = b.block(vec![], Term::Raise(Operand::Copy(payload.into())));
            b.b.blocks[0].term = Term::Call {
                func: Callee::Fn(take, GenericArgs::new_from_slice(&[object.into()])),
                args: vec![Operand::Copy(1.into())],
                dest: payload.into(),
                target: raise,
                unwind: None,
                at: None,
            };
        }
        Inst::Derive(k, f, ty, args) => {
            b = derive(cx, k, f, ty, args, new)?;
        }
    }
    Ok(Some(b.b))
}

fn derive<'a, 'db>(
    cx: &'a Cx<'db>,
    k: Derived,
    f: FunctionId,
    ty: Ty<'db>,
    args: GenericArgs<'db>,
    new: impl Fn(Ty<'db>, &[Ty<'db>]) -> B<'a, 'db>,
) -> Res<B<'a, 'db>> {
    let it = cx.it();
    let sig = cx.open(cx.subst(
        cx.db.callable_item_signature(CallableDefId::FunctionId(f)).instantiate(it, args).skip_norm_wip(),
        args,
    ));
    let mut b = new(sig.output(), sig.inputs());
    let ret = sig.output();
    let this = Place::from(1).then(Proj::Deref);
    let other = Place::from(2).then(Proj::Deref);
    let done = b.block(vec![], Term::Return);
    // The same method, on a field.
    let on = |t: Ty<'db>| {
        let n = if matches!(k, Derived::Eq | Derived::PartialCmp) { 2 } else { 1 };
        Callee::Fn(
            f,
            GenericArgs::new_from_iter(args.iter().enumerate().map(|(i, a)| if i < n { t.into() } else { a })),
        )
    };
    let (ut, bt) = (Ty::new_usize(it), Ty::new_bool(it));
    if k == Derived::Clone && cx.is_copy(ty) {
        b.b.blocks[0] = Bb { stmts: vec![set(RET, Rvalue::Use(Operand::Copy(this)))], term: Term::Return };
        return Ok(b);
    }
    let vs = variants(cx, ty)?;
    let is_enum = vs.len() != 1 || vs[0].0.is_some();
    let mut cases = vec![];
    for &(v, id, n) in &vs {
        let fields: Vec<(Place, Place, Ty<'db>)> = (0..n)
            .map(|i| {
                let p = Proj::Field(v, i);
                Ok((this.then(p), other.then(p), cx.field_ty(ty, v, i)?))
            })
            .collect::<Res<_>>()?;
        let entry = match k {
            Derived::Clone | Derived::Default => {
                let tmp: Vec<Local> = fields.iter().map(|f| b.local(f.2)).collect();
                let mut next = b.block(
                    vec![set(RET, Rvalue::Aggregate(id, tmp.iter().map(|l| Operand::Move((*l).into())).collect()))],
                    Term::Return,
                );
                let mut pads = vec![b.block(vec![], Term::Resume)];
                for l in &tmp {
                    let t = *pads.last().unwrap();
                    pads.push(b.block(vec![], Term::Drop { place: (*l).into(), target: t, unwind: None }));
                }
                for (i, (p, _, t)) in fields.iter().enumerate().rev() {
                    let pad = Some(pads[i]);
                    next = if k == Derived::Clone {
                        b.call_ref(on(*t), p, *t, vec![], tmp[i].into(), next, pad)
                    } else {
                        b.call(on(*t), vec![], tmp[i].into(), next, pad)
                    };
                }
                next
            }
            Derived::Eq => {
                let no = b.block(vec![set(RET, Rvalue::Use(Operand::Const(Const::Bits(0), bt)))], Term::Return);
                let mut next = b.block(vec![set(RET, Rvalue::Use(Operand::Const(Const::Bits(1), bt)))], Term::Return);
                for (p, q, t) in fields.iter().rev() {
                    let (r, o) = (b.local(bt), b.local(cx.mk_ref(*t)));
                    let sw = b
                        .block(vec![], Term::Switch { op: Operand::Copy(r.into()), cases: vec![(0, no)], other: next });
                    let c = b.call_ref(on(*t), p, *t, vec![Operand::Copy(o.into())], r.into(), sw, None);
                    next = b.block(vec![set(o, Rvalue::Addr(q.clone()))], Term::Goto(c));
                }
                next
            }
            Derived::Cmp | Derived::PartialCmp => {
                // `Equal` is variant 1 of `Ordering`, `Some` is variant 1 of `Option`.
                let some = Place::from(RET).then(Proj::Field(Some(1), 0));
                let ordering = if k == Derived::Cmp { ret } else { cx.field_ty(ret, Some(1), 0)? };
                let mut next = b.block(ordering_value(cx, k, ret, ordering, 1)?, Term::Return);
                for (p, q, t) in fields.iter().rev() {
                    let (o, c) = (b.local(cx.mk_ref(*t)), b.local(ut));
                    let mut test = b.block(
                        vec![set(c, Rvalue::Variant(if k == Derived::Cmp { RET.into() } else { some.clone() }))],
                        Term::Switch { op: Operand::Copy(c.into()), cases: vec![(1, next)], other: done },
                    );
                    if k == Derived::PartialCmp {
                        test = b.block(
                            vec![set(c, Rvalue::Variant(RET.into()))],
                            Term::Switch { op: Operand::Copy(c.into()), cases: vec![(1, test)], other: done },
                        );
                    }
                    let call = b.call_ref(on(*t), p, *t, vec![Operand::Copy(o.into())], RET.into(), test, None);
                    next = b.block(vec![set(o, Rvalue::Addr(q.clone()))], Term::Goto(call));
                }
                next
            }
            Derived::Hash => {
                let mut next = done;
                for (p, _, t) in fields.iter().rev() {
                    let u = b.local(cx.unit());
                    next = b.call_ref(on(*t), p, *t, vec![Operand::Copy(2.into())], u.into(), next, None);
                }
                next
            }
            Derived::Debug => {
                // `f.debug_struct_fields_finish(name, &[fields], &[&dyn Debug])`, or only the name.
                let TyKind::Ref(_, fmt, _) = sig.inputs()[1].kind() else { bail!("Formatter expected") };
                let TyKind::Adt(fmt, _) = fmt.kind() else { bail!("Formatter expected") };
                let method = |m: &str| {
                    crate::front::find::inherent(cx.db, fmt.def_id(), m)
                        .ok_or_else(|| format!("Formatter::{m} not found"))
                };
                let text = |s: &str, t| Operand::Const(Const::Str(s.as_bytes().into()), t);
                let str_ref = cx.mk_ref(Ty::new(it, TyKind::Str));
                let title = match id {
                    Some(v) => variant_name(cx, v),
                    None => String::new(),
                };
                let names: Vec<String> = match id {
                    Some(v) => v.fields(cx.db).fields().iter().map(|(_, d)| d.name.as_str().to_owned()).collect(),
                    None => vec![],
                };
                let tuple = id.is_none_or(|v| v.fields(cx.db).shape != hir_def::item_tree::FieldsShape::Record);
                if fields.is_empty() {
                    b.block(
                        vec![],
                        Term::Call {
                            func: Callee::Fn(method("write_str")?, GenericArgs::empty()),
                            args: vec![Operand::Copy(2.into()), text(&title, str_ref)],
                            dest: RET.into(),
                            target: done,
                            unwind: None,
                            at: None,
                        },
                    )
                } else {
                    // Since Rust 1.101, a single function, where the field names follow the title: "Point x y".
                    let old = method("debug_tuple_fields_finish");
                    let split = !tuple && old.is_ok();
                    let title = if tuple || split { title } else { format!("{title} {}", names.join(" ")) };
                    let f = match old {
                        Ok(f) if tuple => f,
                        _ => method("debug_struct_fields_finish")?,
                    };
                    let fsig = cx.open(
                        cx.db
                            .callable_item_signature(CallableDefId::FunctionId(f))
                            .instantiate_identity()
                            .skip_norm_wip(),
                    );
                    let TyKind::Ref(_, values, _) = fsig.inputs()[if split { 3 } else { 2 }].kind() else {
                        bail!("signature of {title}")
                    };
                    let TyKind::Slice(dynamic) = values.kind() else { bail!("signature of {title}") };
                    let array = |t: Ty<'db>| Ty::new_array(it, t, fields.len() as u64);
                    let mut stmts = vec![];
                    let mut items = vec![];
                    for (p, _, t) in &fields {
                        // One more reference: the field may be unsized.
                        let (r, rr, o) = (b.local(cx.mk_ref(*t)), b.local(cx.mk_ref(cx.mk_ref(*t))), b.local(dynamic));
                        stmts.extend([
                            set(r, Rvalue::Addr(p.clone())),
                            set(rr, Rvalue::Addr(r.into())),
                            set(o, Rvalue::Cast(Cast::Unsize, Operand::Copy(rr.into()))),
                        ]);
                        items.push(Operand::Copy(o.into()));
                    }
                    let mut slice = |b: &mut B<'_, 'db>, t: Ty<'db>, items: Vec<Operand<'db>>| {
                        let (a, r, s) =
                            (b.local(array(t)), b.local(cx.mk_ref(array(t))), b.local(cx.mk_ref(Ty::new_slice(it, t))));
                        stmts.extend([
                            set(a, Rvalue::Aggregate(None, items)),
                            set(r, Rvalue::Addr(a.into())),
                            set(s, Rvalue::Cast(Cast::Unsize, Operand::Copy(r.into()))),
                        ]);
                        Operand::Copy(s.into())
                    };
                    let mut args = vec![Operand::Copy(2.into()), text(&title, str_ref)];
                    if split {
                        args.push(slice(&mut b, str_ref, names.iter().map(|n| text(n, str_ref)).collect()));
                    }
                    args.push(slice(&mut b, dynamic, items));
                    b.block(
                        stmts,
                        Term::Call {
                            func: Callee::Fn(f, GenericArgs::empty()),
                            args,
                            dest: RET.into(),
                            target: done,
                            unwind: None,
                            at: None,
                        },
                    )
                }
            }
        };
        cases.push((v.unwrap_or(0) as u128, entry));
    }
    if !is_enum {
        b.b.blocks[0].term = Term::Goto(cases[0].1);
        return Ok(b);
    }
    if k == Derived::Default {
        let TyKind::Adt(a, _) = ty.kind() else { bail!("derive(Default)") };
        let AdtId::EnumId(e) = a.def_id() else { bail!("derive(Default)") };
        let v = crate::front::find::default_variant(cx.db, e).ok_or("default variant not found")?;
        b.b.blocks[0].term = Term::Goto(cases[v as usize].1);
        return Ok(b);
    }
    let (x, y, c) = (b.local(ut), b.local(ut), b.local(bt));
    let dead = b.block(vec![], Term::Unreachable);
    let same = b.block(
        vec![set(x, Rvalue::Variant(this.clone()))],
        Term::Switch { op: Operand::Copy(x.into()), cases, other: dead },
    );
    let entry = match k {
        Derived::Eq | Derived::Cmp | Derived::PartialCmp => {
            let differ = if k == Derived::Eq {
                b.block(vec![set(RET, Rvalue::Use(Operand::Const(Const::Bits(0), bt)))], Term::Return)
            } else {
                let ordering = if k == Derived::Cmp { ret } else { cx.field_ty(ret, Some(1), 0)? };
                let (lt, gt) = (
                    b.block(ordering_value(cx, k, ret, ordering, 0)?, Term::Return),
                    b.block(ordering_value(cx, k, ret, ordering, 2)?, Term::Return),
                );
                b.block(
                    vec![set(c, Rvalue::Bin(Bin::Lt, Operand::Copy(x.into()), Operand::Copy(y.into())))],
                    Term::Switch { op: Operand::Copy(c.into()), cases: vec![(0, gt)], other: lt },
                )
            };
            b.block(
                vec![
                    set(x, Rvalue::Variant(this)),
                    set(y, Rvalue::Variant(other)),
                    set(c, Rvalue::Bin(Bin::Eq, Operand::Copy(x.into()), Operand::Copy(y.into()))),
                ],
                Term::Switch { op: Operand::Copy(c.into()), cases: vec![(0, differ)], other: same },
            )
        }
        Derived::Hash => {
            let isize = Ty::new_int(it, rustc_type_ir::IntTy::Isize);
            let (d, u) = (b.local(isize), b.local(cx.unit()));
            let h = b.call_ref(on(isize), &d.into(), isize, vec![Operand::Copy(2.into())], u.into(), same, None);
            b.block(vec![set(d, Rvalue::Discr(this))], Term::Goto(h))
        }
        _ => same,
    };
    b.b.blocks[0].term = Term::Goto(entry);
    Ok(b)
}

/// `Ordering` number `i`, possibly in `Some`.
fn ordering_value<'db>(cx: &Cx<'db>, k: Derived, ret: Ty<'db>, ordering: Ty<'db>, i: u32) -> Res<Vec<Stmt<'db>>> {
    let adt = |t: Ty<'db>| match t.kind() {
        TyKind::Adt(a, _) => Ok(a.def_id()),
        k => Err(format!("Ordering expected, not {k:?}")),
    };
    let v = cx.variant(adt(ordering)?, Some(i))?;
    if k == Derived::Cmp {
        return Ok(vec![set(RET, Rvalue::Aggregate(Some(v), vec![]))]);
    }
    // The payload is written in its place, then `Some` around it.
    let some = cx.variant(adt(ret)?, Some(1))?;
    let bits = [0xffu128, 0, 1][i as usize];
    Ok(vec![set(RET, Rvalue::Aggregate(Some(some), vec![Operand::Const(Const::Bits(bits), ordering)]))])
}

fn variant_name(cx: &Cx<'_>, v: VariantId) -> String {
    use hir_def::signatures::{StructSignature, UnionSignature};
    match v {
        VariantId::EnumVariantId(v) => {
            let l = hir_def::Lookup::lookup(&v, cx.db);
            l.name.as_str().to_owned()
        }
        VariantId::StructId(s) => StructSignature::of(cx.db, s).name.as_str().to_owned(),
        VariantId::UnionId(u) => UnionSignature::of(cx.db, u).name.as_str().to_owned(),
    }
}
