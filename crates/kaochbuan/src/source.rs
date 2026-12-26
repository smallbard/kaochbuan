//! Items of the source files, from their text only, and what two versions of a project do not see the same way.
//!
//! rust-analyzer could answer more precisely, but its answers cost far more than the few functions translated for
//! nothing. When in doubt, an item counts as changed. Names are compared by digest: a collision has the same effect.
use std::{
    collections::{
        HashMap, HashSet,
        hash_map::Entry::{Occupied, Vacant},
    },
    hash::{DefaultHasher, Hash, Hasher},
};

use base_db::Crate;
use syntax::{
    AstNode, Edition, NodeOrToken, SourceFile, SyntaxKind as K, SyntaxNode, WalkEvent,
    ast::{self, HasName, HasVisibility},
};
use triomphe::Arc;
use vfs::FileId;

/// Digest of a name.
pub type Name = u32;
pub const NONE: u32 = u32::MAX;

pub struct Row {
    pub start: u32,
    pub end: u32,
    /// Enclosing item. The first row is the file itself.
    pub parent: u32,
    pub kind: K,
    pub name: Name,
    /// The same in both versions for the same item: its path, and its rank among those of the same name.
    pub key: u64,
    /// What its users see, and all its text. Comments do not count, except documentation, which macros can read.
    sig: u64,
    all: u64,
    /// Names in what its users see, then in the rest.
    sig_ids: Box<[Name]>,
    ids: Box<[Name]>,
    about: Option<Box<Impl>>,
    /// `const fn`, or an item that contains implementations.
    is_const: bool,
    holds_impl: bool,
}
struct Impl {
    of: Option<Name>,
    /// Its type; `None` if it can be any.
    head: Option<Name>,
}
struct Use {
    leaf: Name,
    path: u64,
    public: bool,
    glob: bool,
}
#[derive(Default)]
pub struct Table {
    pub rows: Vec<Row>,
    uses: Vec<Use>,
    glob: bool,
}

pub fn name(s: &str) -> Name {
    let mut h = DefaultHasher::new();
    s.trim_start_matches("r#").hash(&mut h);
    h.finish() as u32
}
fn is_type(k: K) -> bool {
    matches!(k, K::STRUCT | K::ENUM | K::UNION)
}

/// Digest of the text of `n`, without the nodes that `skip` designates.
fn digest(n: &SyntaxNode, skip: &dyn Fn(&SyntaxNode) -> bool) -> u64 {
    let mut h = DefaultHasher::new();
    let mut walk = n.preorder_with_tokens();
    while let Some(e) = walk.next() {
        match e {
            WalkEvent::Enter(NodeOrToken::Node(c)) if &c != n && skip(&c) => {
                walk.skip_subtree();
                0u8.hash(&mut h);
            }
            WalkEvent::Enter(NodeOrToken::Token(t)) => {
                let doc =
                    t.kind() == K::COMMENT && ["///", "//!", "/**", "/*!"].iter().any(|p| t.text().starts_with(p));
                if doc || !t.kind().is_trivia() {
                    t.text().hash(&mut h);
                }
            }
            _ => {}
        }
    }
    h.finish()
}
fn idents(n: &SyntaxNode, skip: &dyn Fn(&SyntaxNode) -> bool, out: &mut Vec<Name>) {
    let mut walk = n.preorder_with_tokens();
    while let Some(e) = walk.next() {
        match e {
            WalkEvent::Enter(NodeOrToken::Node(c)) if &c != n && skip(&c) => walk.skip_subtree(),
            WalkEvent::Enter(NodeOrToken::Token(t)) if t.kind() == K::IDENT => out.push(name(t.text())),
            _ => {}
        }
    }
}
fn set(mut v: Vec<Name>) -> Box<[Name]> {
    v.sort();
    v.dedup();
    v.into()
}
/// Test code is not part of the program.
fn is_test(n: &SyntaxNode) -> bool {
    n.children().filter(|x| x.kind() == K::ATTR).any(|a| {
        let t: String = a.text().to_string().split_whitespace().collect();
        t == "#[cfg(test)]" || t == "#[test]"
    })
}

impl Table {
    pub fn of(text: &str) -> Table {
        let file = SourceFile::parse(text, Edition::CURRENT).tree();
        let mut t = Table::default();
        let mut h = DefaultHasher::new();
        for a in file.syntax().children().filter(|n| n.kind() == K::ATTR) {
            digest(&a, &|_| false).hash(&mut h);
        }
        let sig = h.finish();
        t.rows.push(Row {
            start: 0,
            end: u32::MAX,
            parent: NONE,
            kind: K::SOURCE_FILE,
            name: 0,
            key: 0,
            sig,
            all: sig,
            sig_ids: [].into(),
            ids: [].into(),
            about: None,
            is_const: false,
            holds_impl: false,
        });
        t.walk(file.syntax(), 0, &mut HashMap::new());
        t
    }
    fn walk(&mut self, n: &SyntaxNode, parent: u32, ranks: &mut HashMap<u64, u32>) {
        for c in n.children() {
            let kind = c.kind();
            if matches!(kind, K::ITEM_LIST | K::ASSOC_ITEM_LIST | K::EXTERN_ITEM_LIST) {
                self.walk(&c, parent, ranks);
                continue;
            }
            if !matches!(
                kind,
                K::FN
                    | K::STRUCT
                    | K::ENUM
                    | K::UNION
                    | K::CONST
                    | K::STATIC
                    | K::TRAIT
                    | K::IMPL
                    | K::MODULE
                    | K::USE
                    | K::EXTERN_CRATE
                    | K::MACRO_RULES
                    | K::MACRO_DEF
                    | K::MACRO_CALL
                    | K::TYPE_ALIAS
                    | K::EXTERN_BLOCK
            ) || is_test(&c)
            {
                continue;
            }
            if let Some(u) = ast::Use::cast(c.clone()) {
                let public = u.visibility().is_some();
                if let Some(t) = u.use_tree() {
                    self.uses(&t, "", public);
                }
                continue;
            }
            if let Some(x) = ast::ExternCrate::cast(c.clone()) {
                let n = x
                    .rename()
                    .and_then(|r| r.name())
                    .map(|n| n.text().to_string())
                    .or_else(|| x.name_ref().map(|n| n.text().to_string()))
                    .unwrap_or_default();
                self.uses.push(Use { leaf: name(&n), path: digest(&c, &|_| false), public: true, glob: false });
                continue;
            }
            let is_body = |x: &SyntaxNode| x.kind() == K::BLOCK_EXPR && x.parent().as_ref() == Some(&c);
            // What changes nothing for the users of the item.
            let hidden = |x: &SyntaxNode| match kind {
                K::FN => is_body(x),
                K::TRAIT => x.kind() == K::BLOCK_EXPR && x.parent().is_some_and(|p| p.kind() == K::FN),
                K::IMPL | K::MODULE | K::EXTERN_BLOCK => {
                    matches!(x.kind(), K::ASSOC_ITEM_LIST | K::ITEM_LIST | K::EXTERN_ITEM_LIST)
                }
                _ => false,
            };
            let header: String = match kind {
                K::IMPL => c
                    .children_with_tokens()
                    .filter(|x| !matches!(x.kind(), K::ASSOC_ITEM_LIST | K::ATTR) && !x.kind().is_trivia())
                    .map(|x| x.to_string().split_whitespace().collect::<Vec<_>>().join(" "))
                    .collect::<Vec<_>>()
                    .join(" "),
                K::MACRO_CALL => ast::MacroCall::cast(c.clone())
                    .and_then(|m| m.path())
                    .map_or_default(|p| p.syntax().text().to_string()),
                _ => c.children().find_map(ast::Name::cast).map_or_default(|n| n.text().to_string()),
            };
            let all = digest(&c, &|_| false);
            let mut sig = digest(&c, &hidden);
            let (mut sig_ids, mut ids) = (vec![], vec![]);
            idents(&c, &hidden, &mut sig_ids);
            let mut about = None;
            match kind {
                K::FN => {
                    // The hidden type depends on the body.
                    if c.children()
                        .filter(|x| x.kind() == K::RET_TYPE)
                        .any(|r| r.descendants().any(|x| x.kind() == K::IMPL_TRAIT_TYPE))
                    {
                        sig = all;
                    }
                    idents(&c, &|x| !is_body(x) && x.parent().as_ref() == Some(&c), &mut ids);
                    // The lengths of the arrays decide the types: what computes them counts even without a call.
                    for a in
                        c.descendants().filter(|x| matches!(x.kind(), K::ARRAY_TYPE | K::ARRAY_EXPR | K::CONST_ARG))
                    {
                        for x in a
                            .children()
                            .filter(|x| ast::Expr::can_cast(x.kind()) || x.kind() == K::CONST_ARG)
                            .skip((a.kind() == K::ARRAY_EXPR) as usize)
                        {
                            idents(&x, &|_| false, &mut sig_ids);
                        }
                    }
                }
                K::IMPL => {
                    if let Some(i) = ast::Impl::cast(c.clone()) {
                        let last = |p: Option<ast::Path>| {
                            p.and_then(|p| p.segment()).and_then(|s| s.name_ref()).map(|n| name(n.text()))
                        };
                        let path = |t: Option<ast::Type>| {
                            let mut t = t;
                            loop {
                                match t {
                                    Some(ast::Type::RefType(r)) => t = r.ty(),
                                    Some(ast::Type::PathType(p)) => return last(p.path()),
                                    _ => return None,
                                }
                            }
                        };
                        let mut params = vec![];
                        for p in c
                            .children()
                            .filter(|x| x.kind() == K::GENERIC_PARAM_LIST)
                            .flat_map(|l| l.children().collect::<Vec<_>>())
                        {
                            if let Some(n) = p.children().find_map(ast::Name::cast) {
                                params.push(name(n.text()));
                            }
                        }
                        about = Some(Box::new(Impl {
                            of: i.trait_().map(|t| path(Some(t)).unwrap_or(0)),
                            head: path(i.self_ty()).filter(|h| !params.contains(h)),
                        }));
                        if i.trait_().is_some()
                            && let Some(l) = c.children().find(|x| x.kind() == K::ASSOC_ITEM_LIST)
                        {
                            // Which defaults of the trait it replaces, and its types.
                            let mut h = DefaultHasher::new();
                            (sig, digest(&l, &|x| x.kind() == K::FN || x.kind() == K::CONST)).hash(&mut h);
                            for x in l.children() {
                                if let Some(n) = x.children().find_map(ast::Name::cast) {
                                    n.text().hash(&mut h);
                                }
                            }
                            sig = h.finish();
                        }
                    }
                }
                K::TRAIT => idents(&c, &|_| false, &mut ids),
                _ => {}
            }
            let named = if kind == K::MACRO_CALL { 0 } else { name(&header) };
            let key = |rank: u32| {
                let mut h = DefaultHasher::new();
                (self.rows[parent as usize].key, kind as u16, &header, rank).hash(&mut h);
                h.finish()
            };
            let rank = ranks.entry(key(NONE)).or_default();
            let key = key(*rank);
            *rank += 1;
            let me = self.rows.len() as u32;
            let r = c.text_range();
            let container = matches!(kind, K::MODULE | K::IMPL | K::TRAIT | K::EXTERN_BLOCK);
            self.rows.push(Row {
                start: r.start().into(),
                end: r.end().into(),
                parent,
                kind,
                name: named,
                key,
                sig,
                all,
                sig_ids: set(sig_ids),
                ids: set(ids),
                about,
                is_const: kind == K::FN && ast::Fn::cast(c.clone()).is_some_and(|f| f.const_token().is_some()),
                holds_impl: !container && c.descendants().any(|x| x.kind() == K::IMPL),
            });
            if container {
                self.walk(&c, me, ranks);
            }
        }
    }
    fn uses(&mut self, t: &ast::UseTree, prefix: &str, public: bool) {
        let own = t.path().map_or_default(|p| p.syntax().text().to_string().replace(' ', ""));
        let path = format!("{prefix}::{own}");
        if let Some(l) = t.use_tree_list() {
            for t in l.use_trees() {
                self.uses(&t, &path, public);
            }
            return;
        }
        let glob = t.star_token().is_some();
        self.glob |= glob;
        let last = path.trim_end_matches("::self").rsplit("::").next().unwrap_or_default();
        let leaf = match t.rename() {
            Some(r) => r.name().map_or("_".into(), |n| n.text().to_string()),
            None => last.to_owned(),
        };
        let mut h = DefaultHasher::new();
        (&path, &leaf, public, glob).hash(&mut h);
        self.uses.push(Use { leaf: name(&leaf), path: h.finish(), public, glob });
    }
    /// Innermost item at this place.
    pub fn at(&self, offset: u32) -> u32 {
        self.rows.iter().rposition(|r| r.start <= offset && offset < r.end).unwrap_or(0) as u32
    }
    pub fn keys(&self) -> HashMap<u64, u32> {
        self.rows.iter().enumerate().map(|(i, r)| (r.key, i as u32)).collect()
    }
}
/// Tables of these texts, with several threads.
pub fn tables(texts: &[(FileId, Arc<str>)]) -> Vec<(FileId, Table)> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        let all: Vec<_> = (0..texts.len().div_ceil(16).min(8))
            .map(|_| {
                std::thread::Builder::new()
                    .name("source".into())
                    .stack_size(64 << 20)
                    .spawn_scoped(s, || {
                        let mut out = vec![];
                        while let Some((f, t)) = texts.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                            out.push((*f, Table::of(t)));
                        }
                        out
                    })
                    .expect("source thread")
            })
            .collect();
        all.into_iter().flat_map(|t| t.join().expect("source")).collect()
    })
}

/// What changed between two versions, by the names that can lead to it.
#[derive(Default)]
pub struct Diff {
    /// Anyone who writes these names is concerned: aliases, constants, macros, traits, re-exports.
    names: HashSet<Name>,
    /// Same thing, but only outside the bodies: elsewhere, the call or the constant is known.
    outside: HashSet<Name>,
    /// Items added or removed: they can hide others for whoever imports `*`.
    free: HashSet<Name>,
    /// Methods added or removed, and the types that have them.
    methods: HashMap<Name, HashSet<Option<Name>>>,
    types: HashSet<Name>,
    traits: HashSet<Name>,
    files: HashMap<FileId, Local>,
    /// New dependencies of a crate.
    pub crates: HashMap<Crate, HashSet<Name>>,
}
#[derive(Default)]
struct Local {
    names: HashSet<Name>,
    /// Its imports changed in a way that can concern everything.
    whole: bool,
}
/// What is known of an item in the new version.
#[derive(Default, Debug, PartialEq)]
pub struct Fate {
    pub sig: bool,
    pub body: bool,
    /// Types that, if the body uses them, make it depend on a change.
    pub heads: Vec<Name>,
}

/// Traits whose implementation gives nothing but the methods it defines, and is not looked at otherwise.
fn plain(t: Name) -> bool {
    static ALL: std::sync::OnceLock<HashSet<Name>> = std::sync::OnceLock::new();
    ALL.get_or_init(|| {
        [
            "Display",
            "Debug",
            "From",
            "TryFrom",
            "FromStr",
            "Default",
            "Clone",
            "PartialEq",
            "Eq",
            "Hash",
            "PartialOrd",
            "Ord",
            "Error",
            "Serialize",
            "Deserialize",
            "AsRef",
        ]
        .iter()
        .map(|n| name(n))
        .collect()
    })
    .contains(&t)
}
/// Names too common to mean that a macro defines them.
fn common(t: Name) -> bool {
    static ALL: std::sync::OnceLock<HashSet<Name>> = std::sync::OnceLock::new();
    ALL.get_or_init(|| {
        [
            "String",
            "Vec",
            "Option",
            "Result",
            "Some",
            "None",
            "Ok",
            "Err",
            "Box",
            "Arc",
            "Rc",
            "Debug",
            "Clone",
            "Copy",
            "PartialEq",
            "Eq",
            "Hash",
            "Default",
            "u8",
            "u16",
            "u32",
            "u64",
            "u128",
            "usize",
            "i8",
            "i16",
            "i32",
            "i64",
            "i128",
            "isize",
            "f32",
            "f64",
            "bool",
            "char",
            "str",
            "derive",
            "std",
            "core",
            "crate",
        ]
        .iter()
        .map(|n| name(n))
        .collect()
    })
    .contains(&t)
}
fn hit(ids: &[Name], set: &HashSet<Name>) -> bool {
    if set.len() < ids.len() {
        set.iter().any(|n| ids.binary_search(n).is_ok())
    } else {
        ids.iter().any(|n| set.contains(n))
    }
}

impl Diff {
    /// `old`: all the files of the old version. `new`: those whose text changed, empty if they are gone.
    pub fn new(old: &HashMap<FileId, Table>, new: &HashMap<FileId, Table>) -> Diff {
        let mut d = Diff::default();
        let (none, mut types, mut traits) = (Table::default(), HashSet::new(), HashMap::<Name, Vec<Name>>::new());
        for t in old.values().chain(new.values()) {
            for r in &t.rows {
                if is_type(r.kind) {
                    types.insert(r.name);
                }
                if r.kind == K::TRAIT {
                    traits.entry(r.name).or_default();
                }
                if r.kind == K::FN
                    && let Some(p) = t.rows.get(r.parent as usize)
                    && p.kind == K::TRAIT
                {
                    traits.entry(p.name).or_default().push(r.name);
                }
            }
        }
        for (f, b) in new {
            let a = old.get(f).unwrap_or(&none);
            let (ka, kb) = (a.keys(), b.keys());
            let pairs = ka
                .iter()
                .map(|(k, i)| (Some(&a.rows[*i as usize]), kb.get(k).map(|i| &b.rows[*i as usize])))
                .chain(kb.iter().filter(|(k, _)| !ka.contains_key(k)).map(|(_, i)| (None, Some(&b.rows[*i as usize]))));
            for (x, y) in pairs {
                if let (Some(x), Some(y)) = (x, y)
                    && x.all == y.all
                    && x.sig == y.sig
                {
                    continue;
                }
                let (r, t) = match (x, y) {
                    (Some(x), _) => (x, a),
                    (_, Some(y)) => (y, b),
                    _ => continue,
                };
                let both = [x, y];
                let both = || both.iter().flatten();
                if both().any(|r| r.holds_impl) {
                    for r in both() {
                        d.types.extend(r.sig_ids.iter().chain(&r.ids).filter(|n| types.contains(n)));
                    }
                }
                if both().any(|r| r.is_const) {
                    d.outside.insert(r.name);
                }
                if let (Some(x), Some(y)) = (x, y)
                    && x.sig == y.sig
                {
                    continue;
                }
                let moved = x.is_none() || y.is_none();
                let parent = t.rows.get(r.parent as usize);
                let of = parent.and_then(|p| p.about.as_ref());
                let member = of.is_some() || parent.is_some_and(|p| p.kind == K::TRAIT);
                match r.kind {
                    K::SOURCE_FILE => {}
                    K::MACRO_RULES | K::MACRO_DEF => {
                        d.names.insert(r.name);
                    }
                    K::TRAIT => {
                        d.names.insert(r.name);
                    }
                    K::IMPL => {
                        let i = r.about.as_ref().expect("impl");
                        let Some(tr) = i.of else { continue };
                        if let Some(m) = traits.get(&tr)
                            && moved
                        {
                            for m in m {
                                d.methods.entry(*m).or_default().insert(i.head.filter(|h| types.contains(h)));
                            }
                        }
                        // Added, it only matters if the language itself, or the search for methods, looks at it.
                        if x.is_none() && (traits.contains_key(&tr) || plain(tr)) {
                            continue;
                        }
                        let mine: Vec<_> =
                            both().flat_map(|r| r.sig_ids.iter()).filter(|n| types.contains(n)).copied().collect();
                        if mine.is_empty() {
                            d.traits.insert(tr);
                            d.names.insert(tr);
                        }
                        d.types.extend(mine);
                    }
                    K::MACRO_CALL => {
                        for n in both().flat_map(|r| r.sig_ids.iter()).copied().filter(|n| !common(*n)) {
                            if types.contains(&n) {
                                d.types.insert(n);
                            }
                            d.free.insert(n);
                            d.names.insert(n);
                        }
                    }
                    // Those of an implementation are part of its signature.
                    K::TYPE_ALIAS if member => {}
                    K::FN | K::CONST if member => {
                        if r.kind == K::CONST {
                            d.outside.insert(r.name);
                            // `<T as Trait>::SIZE`, in a type, only names the trait.
                            if let Some(tr) = of.and_then(|i| i.of) {
                                d.traits.insert(tr);
                                d.types.extend(of.and_then(|i| i.head).filter(|h| types.contains(h)));
                            }
                        }
                        if moved || r.kind == K::CONST {
                            d.methods
                                .entry(r.name)
                                .or_default()
                                .insert(of.and_then(|i| i.head).filter(|h| types.contains(h)));
                        }
                    }
                    k => {
                        if matches!(k, K::TYPE_ALIAS | K::CONST) {
                            d.names.insert(r.name);
                        }
                        if k == K::STATIC {
                            d.outside.insert(r.name);
                        }
                        d.files.entry(*f).or_default().names.insert(r.name);
                        if moved {
                            d.free.insert(r.name);
                        }
                    }
                }
            }
            // Imports.
            let paths = |t: &Table| t.uses.iter().map(|u| u.path).collect::<HashSet<_>>();
            let (pa, pb) = (paths(a), paths(b));
            for (t, other, gone) in [(a, &pb, true), (b, &pa, false)] {
                for u in t.uses.iter().filter(|u| !other.contains(&u.path)) {
                    let l = d.files.entry(*f).or_default();
                    l.names.insert(u.leaf);
                    // An imported trait brings methods into scope without being named again.
                    let named = || {
                        t.rows
                            .iter()
                            .any(|r| r.sig_ids.binary_search(&u.leaf).is_ok() || r.ids.binary_search(&u.leaf).is_ok())
                    };
                    if u.glob
                        || u.leaf == name("_")
                        || !u.public && !types.contains(&u.leaf) && !traits.contains_key(&u.leaf) && !named()
                    {
                        l.whole = true;
                    }
                    if let Some(m) = traits.get(&u.leaf) {
                        l.names.extend(m);
                    }
                    if u.public && u.glob {
                        d.free.extend(old.get(f).into_iter().chain([b]).flat_map(|t| t.rows.iter().map(|r| r.name)));
                    }
                    if u.public && gone {
                        d.names.insert(u.leaf);
                    } else if u.public {
                        d.free.insert(u.leaf);
                    }
                }
            }
        }
        // An alias of a changed alias also changes.
        let through: Vec<&Row> = old
            .iter()
            .flat_map(|(f, t)| t.rows.iter().map(move |r| (f, t, r)))
            .filter(|(_, t, r)| {
                matches!(r.kind, K::TYPE_ALIAS | K::CONST | K::MACRO_RULES | K::MACRO_DEF)
                    && t.rows.get(r.parent as usize).is_none_or(|p| !matches!(p.kind, K::IMPL | K::TRAIT))
                    && r.name != name("_")
            })
            .map(|x| x.2)
            .collect();
        loop {
            let more: Vec<Name> = through
                .iter()
                .filter(|r| !d.names.contains(&r.name) && (hit(&r.sig_ids, &d.names) || hit(&r.sig_ids, &d.outside)))
                .map(|r| r.name)
                .collect();
            if more.is_empty() {
                break;
            }
            d.names.extend(more);
        }
        d
    }
    /// Fate of the item `i` of this file, whose text may not have changed.
    pub fn fate(
        &self,
        f: FileId,
        krates: &[Crate],
        old: &Table,
        i: u32,
        new: Option<(&Table, &HashMap<u64, u32>)>,
    ) -> Fate {
        const LOST: Fate = Fate { sig: true, body: true, heads: vec![] };
        let r = &old.rows[i as usize];
        let local = self.files.get(&f);
        let mut fate = Fate::default();
        let mut at = i;
        while at != NONE {
            let p = &old.rows[at as usize];
            if let Some((t, keys)) = new {
                let Some(q) = keys.get(&p.key).map(|i| &t.rows[*i as usize]) else { return LOST };
                if p.sig != q.sig {
                    return LOST;
                }
                if at == i {
                    fate.body = p.all != q.all;
                }
            }
            // The implementation or the module around an item says how its names are to be read.
            if hit(&p.sig_ids, &self.names) || hit(&p.sig_ids, &self.outside) {
                return LOST;
            }
            at = p.parent;
        }
        if is_type(r.kind) && self.types.contains(&r.name) || r.kind == K::TRAIT && self.traits.contains(&r.name) {
            return LOST;
        }
        // Its own name does not make an item depend on itself.
        let scope = |ids: &[Name]| {
            ids.iter().any(|n| {
                *n != r.name
                    && (local.is_some_and(|l| l.names.contains(n))
                        || old.glob && self.free.contains(n)
                        || krates.iter().any(|k| self.crates.get(k).is_some_and(|s| s.contains(n))))
            })
        };
        fate.sig = scope(&r.sig_ids) || local.is_some_and(|l| l.whole) && r.kind != K::FN;
        fate.body |= fate.sig || scope(&r.ids) || hit(&r.ids, &self.names) || local.is_some_and(|l| l.whole);
        if fate.body {
            return fate;
        }
        let mut heads: HashSet<Option<Name>> = HashSet::new();
        for n in r.sig_ids.iter().chain(&r.ids) {
            if let Some(h) = self.methods.get(n) {
                heads.extend(h);
            }
        }
        if heads.contains(&None) {
            fate.body = true;
        } else {
            fate.heads = heads.into_iter().flatten().collect();
        }
        fate
    }
}
/// Adds the tables that are missing or whose text changed; returns the files concerned.
pub fn refresh(
    tables: &mut HashMap<FileId, Table>,
    texts: &mut HashMap<FileId, Arc<str>>,
    now: &[(FileId, Arc<str>)],
) -> Vec<FileId> {
    let stale: Vec<_> = now
        .iter()
        .filter(|(f, t)| match texts.entry(*f) {
            Occupied(mut e) => {
                let new = *e.get() != *t;
                if new {
                    e.insert(t.clone());
                }
                new
            }
            Vacant(e) => {
                e.insert(t.clone());
                true
            }
        })
        .cloned()
        .collect();
    let done = self::tables(&stale);
    let all = done.iter().map(|(f, _)| *f).collect();
    tables.extend(done);
    all
}
/// Files whose text is not the same, with their new table.
pub fn changed(texts: &HashMap<FileId, Arc<str>>, now: &[(FileId, Arc<str>)]) -> HashMap<FileId, Table> {
    let known: HashSet<FileId> = now.iter().map(|(f, _)| *f).collect();
    let differ: Vec<_> =
        now.iter().filter(|(f, t)| texts.get(f).is_none_or(|o| !Arc::ptr_eq(o, t) && **o != **t)).cloned().collect();
    let mut all: HashMap<_, _> = tables(&differ).into_iter().collect();
    for f in texts.keys().filter(|f| !known.contains(f)) {
        all.insert(*f, Table::default());
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Fate, between two versions of a project, of an item of its first file: `n` unchanged, `b` body, `s` signature,
    /// `h` depends on the types used.
    fn fates(old: &[&str], new: &[&str], items: &[&str]) -> String {
        let id = |i: usize| FileId::from_raw(i as u32);
        let table = |v: &[&str]| v.iter().enumerate().map(|(i, t)| (id(i), Table::of(t))).collect::<HashMap<_, _>>();
        let (a, mut b) = (table(old), table(new));
        b.retain(|f, _| old.get(f.index() as usize) != new.get(f.index() as usize));
        let d = Diff::new(&a, &b);
        items
            .iter()
            .map(|n| {
                let (f, i) = a
                    .iter()
                    .find_map(|(f, t)| {
                        t.rows.iter().position(|r| r.name == name(n) && r.kind != K::IMPL).map(|i| (*f, i))
                    })
                    .unwrap_or_else(|| panic!("{n}"));
                let keys = b.get(&f).map(|t| (t, t.keys()));
                let fate = d.fate(f, &[], &a[&f], i as u32, keys.as_ref().map(|(t, k)| (*t, k)));
                if fate.sig {
                    's'
                } else if fate.body {
                    'b'
                } else if !fate.heads.is_empty() {
                    'h'
                } else {
                    'n'
                }
            })
            .collect()
    }
    #[test]
    fn bodies_and_signatures() {
        let old = "fn f() -> u8 { 1 }\nfn g() { f(); }\nfn h() -> impl Copy { 1 }\nstruct S { a: u8 }\nfn k() {}";
        assert_eq!(
            fates(
                &[old],
                &[
                    "// note\nfn k() {}\nfn f() -> u8 { 2 }\nfn g() { f(); }\nfn h() -> impl Copy { 1 }\nstruct S { a: u8 }"
                ],
                &["f", "g", "h", "S", "k"]
            ),
            "bnnnn"
        );
        assert_eq!(
            fates(
                &[old],
                &["fn f() -> u16 { 1 }\nfn g() { f(); }\nfn h() -> impl Copy { 2 }\nstruct S { a: u16 }"],
                &["f", "g", "h", "S", "k"]
            ),
            "sbsss"
        ); // `k` is gone.
        assert_eq!(fates(&[old], &[&format!("#![no_std]\n{old}")], &["g"]), "s");
        assert_eq!(fates(&[old], &[&format!("{old}\n#[cfg(test)] mod tests {{ fn f() {{}} }}")], &["g"]), "n");
    }
    #[test]
    fn names_from_elsewhere() {
        // An alias, a constant or a macro acts from a distance, even through another one.
        let user = "use crate::a::*; struct A { x: Id } struct B { x: [u8; N] } fn f() { go!() } fn g() -> Two { loop {} } fn h() { 1; }";
        let defs = "pub type Id = u8; pub type Two = (Id, Id); pub const N: usize = size(); const fn size() -> usize { 1 } macro_rules! go { () => { 1 } }";
        assert_eq!(
            fates(&[user, defs], &[user, &defs.replace("Id = u8", "Id = u16")], &["A", "B", "f", "g", "h"]),
            "snnsn"
        );
        assert_eq!(
            fates(&[user, defs], &[user, &defs.replace("{ 1 } macro", "{ 2 } macro")], &["A", "B", "f", "g", "h"]),
            "nsnnn"
        );
        assert_eq!(
            fates(&[user, defs], &[user, &defs.replace("=> { 1 }", "=> { 2 }")], &["A", "B", "f", "g", "h"]),
            "nnbnn"
        );
    }
    #[test]
    fn imports() {
        let (a, b) = ("use x::One; fn f() { One::go() } fn g() { 1.min(2) }", "pub use x::One; pub use y::Two;");
        assert_eq!(fates(&[a, b], &["use y::One; fn f() { One::go() } fn g() { 1.min(2) }", b], &["f", "g"]), "bn");
        // Perhaps a trait: its methods are in scope without its name being written.
        assert_eq!(
            fates(&[a, b], &["use x::One; use x::Other; fn f() { One::go() } fn g() { 1.min(2) }", b], &["f", "g"]),
            "bb"
        );
        assert_eq!(fates(&[a, b], &[a, "pub use z::One; pub use y::Two;"], &["f", "g"]), "bn");
        // A new item hides what a `*` brought.
        let a = "use crate::b::*; fn f() { go() } fn g() { stop() }";
        assert_eq!(fates(&[a, ""], &[a, "pub fn go() {}"], &["f", "g"]), "bn");
    }
    #[test]
    fn implementations() {
        let (a, b) = (
            "fn f(s: S) { s.go() } fn g(s: S) { s.stop() } struct S; struct T;",
            "trait Go { fn go(&self) {} type Out; } impl Go for S { type Out = u8; }",
        );
        let to = |b: &str| {
            fates(
                &[a, "trait Go { fn go(&self) {} type Out; } impl Go for S { type Out = u8; }"],
                &[a, b],
                &["f", "g", "S", "T"],
            )
        };
        assert_eq!(to(b), "nnnn");
        assert_eq!(to(&b.replace("= u8", "= u16")), "nnsn");
        assert_eq!(to(&b.replace("= u8;", "= u8; fn go(&self) {}")), "hnsn");
        assert_eq!(to(&format!("{b} impl S {{ fn stop(&self) {{}} }}")), "nhnn");
        assert_eq!(to(&format!("{b} impl Drop for T {{ fn drop(&mut self) {{}} }}")), "nnns");
        assert_eq!(to(&format!("{b} impl Go for T {{ type Out = u8; }}")), "hnnn");
        assert_eq!(to(&format!("{b} const _: () = {{ impl Drop for T {{ fn drop(&mut self) {{}} }} }};")), "nnns");
    }
}
