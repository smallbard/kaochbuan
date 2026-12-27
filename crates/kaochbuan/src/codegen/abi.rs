//! Calling convention: where the System V x86-64 ABI, or that of Rust, places each argument and the result.
use hir_ty::{
    layout::Layout,
    next_solver::{Ty, TyKind},
};
use rustc_abi::{BackendRepr, Primitive, Scalar};
use rustc_type_ir::inherent::IntoKind;

use crate::{Res, bail, il::ty::Cx};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Class {
    Int,
    /// Signed integer of less than 32 bits, to be extended.
    Signed,
    Sse,
}
#[derive(Clone, Copy, Debug)]
pub enum At {
    Int(u8),
    Sse(u8),
    Stack(u32),
}
/// Piece of an argument or of the result, and the register that carries it.
#[derive(Clone, Copy, Debug)]
pub struct Piece {
    pub arg: u32,
    pub off: u32,
    pub size: u32,
    pub class: Class,
    pub at: At,
    pub by_ref: bool,
}
#[derive(Debug)]
pub struct Sig {
    pub pieces: Vec<Piece>,
    pub sizes: Vec<usize>,
    pub ret: Vec<Piece>,
    pub ret_size: usize,
    pub sret: bool,
    pub words: usize,
}
fn scalar(s: &Scalar) -> Class {
    match s.primitive() {
        Primitive::Float(_) => Class::Sse,
        Primitive::Int(i, true) if i.size().bytes() < 4 => Class::Signed,
        _ => Class::Int,
    }
}
/// Class of each eight-byte word of a C aggregate.
fn classify<'db>(cx: &Cx<'db>, t: Ty<'db>, off: usize, out: &mut [Option<Class>; 2]) -> Res<()> {
    let l = cx.layout(t)?;
    if l.size.bytes() == 0 {
        return Ok(());
    }
    let mut put = |o: usize, c: Class| {
        let w = &mut out[(off + o) / 8];
        *w = Some(match (*w, c) {
            (None | Some(Class::Sse), Class::Sse) => Class::Sse,
            _ => Class::Int,
        });
    };
    let dl = cx.db.target_data_layout_or_default(cx.env.krate);
    match &l.backend_repr {
        BackendRepr::Scalar(s) if l.size.bytes() > 8 => match s.primitive() {
            Primitive::Int(..) => {
                put(0, Class::Int);
                put(8, Class::Int);
            }
            p => bail!("{p:?} in a C signature"),
        },
        BackendRepr::Scalar(s) => put(0, scalar(s)),
        BackendRepr::ScalarPair(a, b) => {
            let b_offset = a.size(dl).align_to(b.align(dl).abi);
            put(0, scalar(a));
            put(b_offset.bytes_usize(), scalar(b));
        }
        _ => match t.kind() {
            TyKind::Adt(a, args) if !a.is_enum() => {
                let v = match a.def_id() {
                    hir_def::AdtId::StructId(s) => s.into(),
                    hir_def::AdtId::UnionId(u) => u.into(),
                    _ => unreachable!(),
                };
                for i in 0..cx.field_count(v) {
                    classify(cx, cx.field_of(v, i, args), off + l.fields.offset(i as usize).bytes_usize(), out)?;
                }
            }
            TyKind::Tuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    classify(cx, t, off + l.fields.offset(i).bytes_usize(), out)?;
                }
            }
            TyKind::Array(e, n) => {
                let s = cx.size(e)?;
                for i in 0..cx.len(n)? as usize {
                    classify(cx, e, off + i * s, out)?;
                }
            }
            _ => {
                for w in off / 8..(off + l.size.bytes_usize()).div_ceil(8) {
                    out[w] = Some(Class::Int);
                }
            }
        },
    }
    Ok(())
}
/// Pieces of a value: `None` if it goes through memory.
fn pieces<'db>(cx: &Cx<'db>, t: Ty<'db>, rust: bool, ret: bool) -> Res<Option<Vec<(u32, u32, Class)>>> {
    let l: &Layout = cx.layout(t)?;
    let n = l.size.bytes() as u32;
    if n == 0 {
        return Ok(Some(vec![]));
    }
    let dl = cx.db.target_data_layout_or_default(cx.env.krate);
    match &l.backend_repr {
        BackendRepr::Scalar(s) if n <= 8 => return Ok(Some(vec![(0, n, scalar(s))])),
        BackendRepr::SimdVector { .. } if n == 16 && !rust => return Ok(Some(vec![(0, 16, Class::Sse)])),
        BackendRepr::ScalarPair(a, b) if rust => {
            let b_offset = a.size(dl).align_to(b.align(dl).abi);
            return Ok(Some(vec![
                (0, a.size(dl).bytes() as u32, scalar(a)),
                (b_offset.bytes() as u32, b.size(dl).bytes() as u32, scalar(b)),
            ]));
        }
        _ => {}
    }
    if rust {
        // The Rust ABI is only safe here for scalars and large aggregates, passed by address.
        if n > if ret { 32 } else { 16 } {
            return Ok(None);
        }
        bail!("passing {t:?} through the Rust ABI");
    }
    if n > 16 {
        return Ok(None);
    }
    let mut w = [None; 2];
    classify(cx, t, 0, &mut w)?;
    w.iter()
        .zip([0, 8])
        .filter(|(_, off)| *off < n)
        .map(|(c, off)| {
            Ok((
                off,
                (n - off).min(8),
                c.ok_or_else(|| format!("passing {t:?} to C: nothing but padding at offset {off}"))?,
            ))
        })
        .collect::<Res<Vec<_>>>()
        .map(Some)
}
fn on_stack(words: &mut u32, arg: u32, off: u32, size: u32, class: Class, by_ref: bool) -> Piece {
    let at = At::Stack(*words);
    *words += size.div_ceil(8);
    Piece { arg, off, size, class, at, by_ref }
}
impl Sig {
    pub fn new<'db>(cx: &Cx<'db>, args: &[Ty<'db>], ret: Ty<'db>, rust: bool) -> Res<Sig> {
        let (mut int, mut sse, mut words) = (0u8, 0u8, 0u32);
        let mut s = Sig { pieces: vec![], sizes: vec![], ret: vec![], ret_size: 0, sret: false, words: 0 };
        if !ret.is_never() {
            s.ret_size = cx.size(ret)?;
            match pieces(cx, ret, rust, true)? {
                None => {
                    s.sret = true;
                    int = 1;
                }
                Some(p) => {
                    let (mut i, mut f) = (0, 0);
                    for (off, size, class) in p {
                        let at = if class == Class::Sse {
                            f += 1;
                            At::Sse(f - 1)
                        } else {
                            i += 1;
                            At::Int(i - 1)
                        };
                        s.ret.push(Piece { arg: 0, off, size, class, at, by_ref: false });
                    }
                }
            }
        }
        for (a, t) in args.iter().enumerate() {
            let arg = a as u32;
            let size = cx.size(*t)?;
            s.sizes.push(size);
            match pieces(cx, *t, rust, false)? {
                None if rust => {
                    if int < 6 {
                        int += 1;
                        s.pieces.push(Piece {
                            arg,
                            off: 0,
                            size: 8,
                            class: Class::Int,
                            at: At::Int(int - 1),
                            by_ref: true,
                        });
                    } else {
                        let p = on_stack(&mut words, arg, 0, 8, Class::Int, true);
                        s.pieces.push(p);
                    }
                }
                None => {
                    if cx.layout(*t)?.align.bytes() > 8 {
                        bail!("argument {t:?} aligned on the stack");
                    }
                    let p = on_stack(&mut words, arg, 0, size as u32, Class::Int, false);
                    s.pieces.push(p);
                }
                Some(p) => {
                    let (ni, nf) = (
                        p.iter().filter(|p| p.2 != Class::Sse).count() as u8,
                        p.iter().filter(|p| p.2 == Class::Sse).count() as u8,
                    );
                    // In C, an aggregate goes entirely in registers or entirely on the stack.
                    let fits = int + ni <= 6 && sse + nf <= 8;
                    // On the stack, an `i128` starts at a multiple of 16.
                    if !fits && !rust && cx.layout(*t)?.align.bytes() > 8 {
                        words = words.next_multiple_of(2);
                    }
                    for (off, size, class) in p {
                        let reg = if class == Class::Sse {
                            if (fits || rust) && sse < 8 {
                                sse += 1;
                                Some(At::Sse(sse - 1))
                            } else {
                                None
                            }
                        } else if (fits || rust) && int < 6 {
                            int += 1;
                            Some(At::Int(int - 1))
                        } else {
                            None
                        };
                        let p = match reg {
                            Some(at) => Piece { arg, off, size, class, at, by_ref: false },
                            None => on_stack(&mut words, arg, off, size, class, false),
                        };
                        s.pieces.push(p);
                    }
                }
            }
        }
        s.words = words as usize;
        Ok(s)
    }
}
/// Signature of a function pointer type.
pub fn sig_of<'db>(cx: &Cx<'db>, t: Ty<'db>) -> Res<Sig> {
    let TyKind::FnPtr(_, header) = t.kind() else { bail!("function pointer expected") };
    let abi = format!("{:?}", header.abi());
    let sig = cx.open(t.callable_sig(cx.it()).ok_or("pointer signature")?);
    let args: Vec<_> = sig.inputs().iter().map(|t| cx.norm(*t)).collect();
    Sig::new(cx, &args, cx.norm(sig.output()), abi.starts_with("Rust"))
}
