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
use cfg::CfgOptions;
use syntax::{
    AstNode, Edition, NodeOrToken, SourceFile, SyntaxKind as K, SyntaxNode, WalkEvent,
    ast::{self, HasName, HasVisibility},
};
use triomphe::Arc;
use vfs::FileId;

/// Digest of a name.
pub type Name = u32;
pub const NONE: u32 = u32::MAX;
/// What comes before the name of a macro, in place of the module.
const MACRO: Name = 1;

pub struct Row {
    pub start: u32,
    pub end: u32,
    /// Enclosing item. The first row is the file itself.
    pub parent: u32,
    pub kind: K,
    pub name: Name,
    public: bool,
    /// The same in both versions for the same item: its path, and its rank among those of the same name.
    pub key: u64,
    /// What its users see, and all its text. Comments do not count, except documentation, which macros can read.
    sig: u64,
    all: u64,
    /// Names in what its users see, then in the rest.
    sig_ids: Ids,
    ids: Ids,
    about: Option<Box<Impl>>,
    /// `const fn`, or an item that contains implementations.
    is_const: bool,
    holds_impl: bool,
}
/// Names that a text writes, by the way it does, which tells what they can designate.
#[derive(Default)]
struct Ids {
    /// Alone or at the start of a path.
    bare: Box<[Name]>,
    /// After `::`, with what comes before.
    path: Box<[(Name, Name)]>,
    /// Methods called with a dot.
    call: Box<[Name]>,
}
impl Ids {
    fn all(&self) -> impl Iterator<Item = Name> {
        self.bare.iter().copied().chain(self.path.iter().map(|p| p.1)).chain(self.call.iter().copied())
    }
    /// Names of methods and associated constants.
    fn members(&self) -> impl Iterator<Item = Name> {
        self.path.iter().filter(|p| p.0 != MACRO).map(|p| p.1).chain(self.call.iter().copied())
    }
}
struct Impl {
    of: Option<Name>,
    /// Its type; `None` if it can be any.
    head: Option<Name>,
    /// It gives types or constants, that the code can use without naming it.
    gives: bool,
}
struct Use {
    leaf: Name,
    /// The name it has where it comes from.
    last: Name,
    path: u64,
    public: bool,
    glob: bool,
}
#[derive(Default)]
pub struct Table {
    pub rows: Vec<Row>,
    uses: Vec<Use>,
    glob: bool,
    /// Names that its imports write.
    imported: HashSet<Name>,
    /// Among them, those that can come from the imports of another module of the crate.
    near: HashSet<Name>,
    near_glob: bool,
}

pub fn name(s: &str) -> Name {
    let mut h = DefaultHasher::new();
    s.trim_start_matches("r#").hash(&mut h);
    h.finish() as u32
}
fn is_type(k: K) -> bool {
    matches!(k, K::STRUCT | K::ENUM | K::UNION)
}

/// How to read a text whose `cfg` are known: what they remove is not there. By default, they are only text.
#[derive(Default)]
pub struct Options<'a> {
    pub cfg: Option<&'a CfgOptions>,
    /// Macros that only put a `cfg` on the items that they receive, with its condition.
    pub wrappers: HashMap<Name, String>,
}
impl Options<'_> {
    /// Value of the condition of a `cfg`, without its parentheses.
    fn is_on(&self, text: &str) -> Option<bool> {
        Some(is_on(self.cfg?, text.trim()))
    }
    /// The code is that of a test program.
    fn has_tests(&self) -> bool {
        self.is_on("test") == Some(true)
    }
    /// True if an attribute removes this node.
    fn is_off(&self, n: &SyntaxNode) -> bool {
        self.cfg.is_some()
            && n.children().filter(|x| x.kind() == K::ATTR).any(|a| {
                let t = a.text().to_string();
                let inner = t.trim_start_matches(['#', '!', '[', ' ']);
                inner
                    .strip_prefix("cfg")
                    .map(str::trim_start)
                    .filter(|t| t.starts_with('('))
                    .is_some_and(|t| self.is_on(within(t)) == Some(false))
            })
    }
}
/// What is between the parenthesis that starts this text and the one that closes it.
fn within(t: &str) -> &str {
    let mut depth = 0;
    for (i, c) in t.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return &t[1..i];
                }
            }
            _ => {}
        }
    }
    t.get(1..).unwrap_or("")
}
/// Can this text depend on `cfg(test)`? In an attribute, `cfg!` or `cfg_attr`.
pub fn speaks_of_tests(text: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices("cfg").any(|(i, _)| {
        let rest = text[i..].trim_start_matches(word).trim_start().trim_start_matches('!').trim_start();
        rest.starts_with('(') && within(rest).split(|c| !word(c)).any(|w| w == "test")
    })
}
/// The parts of a text that commas separate.
fn parts(t: &str) -> Vec<&str> {
    let (mut depth, mut start, mut all) = (0, 0, vec![]);
    for (i, c) in t.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                all.push(&t[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    all.push(&t[start..]);
    all.into_iter().map(str::trim).filter(|p| !p.is_empty()).collect()
}
fn is_on(cfg: &CfgOptions, t: &str) -> bool {
    let call =
        |n: &str| t.strip_prefix(n).map(str::trim_start).filter(|t| t.starts_with('(')).map(|t| parts(within(t)));
    if let Some(p) = call("all") {
        return p.iter().all(|p| is_on(cfg, p));
    }
    if let Some(p) = call("any") {
        return p.iter().any(|p| is_on(cfg, p));
    }
    if let Some(p) = call("not") {
        return !p.iter().all(|p| is_on(cfg, p));
    }
    match t.split_once('=') {
        Some((k, v)) => cfg.get_cfg_values(k.trim()).any(|x| x.as_str() == v.trim().trim_matches('"')),
        None => t == "true" || cfg.get_cfg_keys().any(|x| x.as_str() == t),
    }
}
/// Macros of this text that only put a `cfg` on the items that they receive.
pub fn wrappers(text: &str, all: &mut HashMap<Name, String>) {
    for (i, _) in text.match_indices("macro_rules!") {
        let Some((n, rest)) = text[i + 12..].split_once('{') else { continue };
        let body: String = rest.chars().take(600).filter(|c| !c.is_whitespace()).collect();
        let Some(body) = body.strip_prefix("($($item:item)*)=>{$(") else { continue };
        let Some((attrs, _)) = body.split_once("$item)*}") else { continue };
        if let Some(c) = attrs.strip_prefix("#[cfg") {
            all.insert(name(n.trim()), within(c).to_owned());
        }
    }
}

/// Digest of the text of `n`, without the nodes that `skip` designates.
fn digest(n: &SyntaxNode, o: &Options, skip: &dyn Fn(&SyntaxNode) -> bool) -> u64 {
    let mut h = DefaultHasher::new();
    let mut walk = n.preorder_with_tokens();
    while let Some(e) = walk.next() {
        match e {
            WalkEvent::Enter(NodeOrToken::Node(c)) if &c != n && o.is_off(&c) => walk.skip_subtree(),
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
                // `cfg!(..)`, `cfg_attr(..)`, or the arguments of a macro.
                if o.cfg.is_some() && ["cfg", "cfg_attr"].contains(&t.text()) {
                    let after: String = std::iter::successors(t.next_token(), |t| t.next_token())
                        .take(200)
                        .map(|t| t.text().to_string())
                        .collect();
                    let after = after.trim_start_matches(['!', ' ', '\n']);
                    if after.starts_with('(') {
                        let c = within(after);
                        o.is_on(if t.text() == "cfg" { c } else { parts(c).first().copied().unwrap_or("") })
                            .hash(&mut h);
                    }
                }
            }
            _ => {}
        }
    }
    h.finish()
}
#[derive(Default)]
struct Found {
    bare: Vec<Name>,
    path: Vec<(Name, Name)>,
    call: Vec<Name>,
}
impl Found {
    fn set(mut self) -> Ids {
        for v in [&mut self.bare, &mut self.call] {
            v.sort();
            v.dedup();
        }
        self.path.sort();
        self.path.dedup();
        Ids { bare: self.bare.into(), path: self.path.into(), call: self.call.into() }
    }
    /// Notes the names of `n`, except the one that each item, field or parameter gives itself. The fields do not count
    /// either: their type leads to them. `defines`: a macro can make any item from the names it receives, so they all count.
    fn read(&mut self, n: &SyntaxNode, o: &Options, skip: &dyn Fn(&SyntaxNode) -> bool, defines: bool) {
        let mut tokens = vec![];
        let mut walk = n.preorder_with_tokens();
        while let Some(e) = walk.next() {
            match e {
                WalkEvent::Enter(NodeOrToken::Node(c)) if &c != n && (skip(&c) || o.is_off(&c)) => {
                    walk.skip_subtree();
                    tokens.push(None);
                }
                WalkEvent::Enter(NodeOrToken::Token(t)) if !t.kind().is_trivia() => tokens.push(Some(t)),
                _ => {}
            }
        }
        // In the arguments of a macro, `::` and `..` are two tokens.
        let text = |i: usize| tokens.get(i).and_then(|t| t.as_ref()).map_or("", |t| t.text());
        let path = |i: usize| match text(i) {
            "::" => 1,
            ":" if i > 0 && text(i - 1) == ":" => 2,
            _ => 0,
        };
        for (i, t) in tokens.iter().enumerate() {
            let Some(t) = t.as_ref().filter(|t| t.kind() == K::IDENT) else { continue };
            let is_new = t
                .parent()
                .filter(|p| p.kind() == K::NAME)
                .and_then(|p| p.parent())
                .is_some_and(|p| p.kind() != K::IDENT_PAT);
            // Nor do the parameters of a macro: `$name`.
            if is_new || i > 0 && text(i - 1) == "$" {
                continue;
            }
            let me = name(t.text());
            let follows = text(i + 1) == "::" || text(i + 1) == ":" && text(i + 2) == ":";
            let before = if i > 0 { path(i - 1) } else { 0 };
            let called = text(i + 1) == "!" && text(i + 2) != "=";
            if called {
                self.path.push((MACRO, me));
            } else if t.parent_ancestors().any(|p| p.kind() == K::USE_TREE) {
                self.path.push((0, me));
            } else if before > 0 {
                let q = i.checked_sub(1 + before).map_or(0, |q| match text(q) {
                    "" => 0,
                    ">" => name("Self"),
                    t => name(t),
                });
                self.path.push((q, me));
            } else if i > 0 && text(i - 1) == "." && !(i > 1 && text(i - 2) == ".") {
                if follows || text(i + 1) == "(" {
                    self.call.push(me);
                }
            } else if defines || follows || text(i + 1) != ":" {
                self.bare.push(me);
            }
        }
    }
}
/// Visible from the other crates.
fn is_public(v: Option<ast::Visibility>) -> bool {
    v.is_some_and(|v| v.syntax().text() == "pub")
}
/// Test code is not part of the program, unless it is that of the tests.
fn is_test(n: &SyntaxNode) -> bool {
    n.children().filter(|x| x.kind() == K::ATTR).any(|a| {
        let t: String = a.text().to_string().split_whitespace().collect();
        t == "#[cfg(test)]" || t == "#[test]"
    })
}

impl Table {
    pub fn of(text: &str) -> Table {
        Table::with(text, &Options::default())
    }
    pub fn with(text: &str, o: &Options) -> Table {
        let file = SourceFile::parse(text, Edition::CURRENT).tree();
        let mut t = Table::default();
        if o.is_off(file.syntax()) {
            return t;
        }
        let mut h = DefaultHasher::new();
        for a in file.syntax().children().filter(|n| n.kind() == K::ATTR) {
            digest(&a, o, &|_| false).hash(&mut h);
        }
        let sig = h.finish();
        t.rows.push(Row {
            start: 0,
            end: u32::MAX,
            parent: NONE,
            kind: K::SOURCE_FILE,
            name: 0,
            public: true,
            key: 0,
            sig,
            all: sig,
            sig_ids: Default::default(),
            ids: Default::default(),
            about: None,
            is_const: false,
            holds_impl: false,
        });
        t.walk(file.syntax(), 0, o, &mut HashMap::new());
        t
    }
    fn walk(&mut self, n: &SyntaxNode, parent: u32, o: &Options, ranks: &mut HashMap<u64, u32>) {
        for c in n.children() {
            let kind = c.kind();
            if matches!(kind, K::ITEM_LIST | K::ASSOC_ITEM_LIST | K::EXTERN_ITEM_LIST) {
                self.walk(&c, parent, o, ranks);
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
            ) || is_test(&c) && !o.has_tests()
                || o.is_off(&c)
            {
                continue;
            }
            if !o.wrappers.is_empty() && matches!(kind, K::MACRO_RULES | K::MACRO_CALL) {
                let n = if kind == K::MACRO_RULES {
                    c.children().find_map(ast::Name::cast).map(|n| name(n.text()))
                } else {
                    ast::MacroCall::cast(c.clone())
                        .and_then(|m| m.path()?.segment()?.name_ref())
                        .map(|n| name(n.text()))
                };
                if let Some(cond) = n.and_then(|n| o.wrappers.get(&n)) {
                    if kind == K::MACRO_CALL
                        && o.is_on(cond) != Some(false)
                        && let Some(items) = c.children().find(|x| x.kind() == K::TOKEN_TREE)
                    {
                        let t = items.text().to_string();
                        self.walk(
                            SourceFile::parse(&t[1..t.len().saturating_sub(1).max(1)], Edition::CURRENT)
                                .tree()
                                .syntax(),
                            parent,
                            o,
                            ranks,
                        );
                    }
                    continue;
                }
            }
            if let Some(u) = ast::Use::cast(c.clone()) {
                let public = is_public(u.visibility());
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
                self.imported.insert(name(&n));
                self.uses.push(Use {
                    leaf: name(&n),
                    last: name(&n),
                    path: digest(&c, o, &|_| false),
                    public: true,
                    glob: false,
                });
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
            let all = digest(&c, o, &|_| false);
            let mut sig = digest(&c, o, &hidden);
            let (mut sig_ids, mut ids) = (Found::default(), Found::default());
            sig_ids.read(&c, o, &hidden, kind == K::MACRO_CALL);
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
                    ids.read(&c, o, &|x| !is_body(x) && x.parent().as_ref() == Some(&c), false);
                    // The lengths of the arrays decide the types: what computes them counts even without a call.
                    for a in
                        c.descendants().filter(|x| matches!(x.kind(), K::ARRAY_TYPE | K::ARRAY_EXPR | K::CONST_ARG))
                    {
                        for x in a
                            .children()
                            .filter(|x| ast::Expr::can_cast(x.kind()) || x.kind() == K::CONST_ARG)
                            .skip((a.kind() == K::ARRAY_EXPR) as usize)
                        {
                            sig_ids.read(&x, o, &|_| false, false);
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
                            gives: c
                                .children()
                                .filter(|x| x.kind() == K::ASSOC_ITEM_LIST)
                                .flat_map(|l| l.children())
                                .any(|x| matches!(x.kind(), K::TYPE_ALIAS | K::CONST)),
                        }));
                        if i.trait_().is_some()
                            && let Some(l) = c.children().find(|x| x.kind() == K::ASSOC_ITEM_LIST)
                        {
                            // Which defaults of the trait it replaces, and its types.
                            let mut h = DefaultHasher::new();
                            (sig, digest(&l, o, &|x| x.kind() == K::FN || x.kind() == K::CONST)).hash(&mut h);
                            for x in l.children().filter(|x| !o.is_off(x)) {
                                if let Some(n) = x.children().find_map(ast::Name::cast) {
                                    n.text().hash(&mut h);
                                }
                            }
                            sig = h.finish();
                        }
                    }
                }
                K::TRAIT => ids.read(&c, o, &|_| false, false),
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
                public: is_public(c.children().find_map(ast::Visibility::cast))
                    || matches!(kind, K::MACRO_RULES | K::MACRO_DEF | K::MACRO_CALL),
                key,
                sig,
                all,
                sig_ids: sig_ids.set(),
                ids: ids.set(),
                about,
                is_const: kind == K::FN && ast::Fn::cast(c.clone()).is_some_and(|f| f.const_token().is_some()),
                holds_impl: !container && c.descendants().any(|x| x.kind() == K::IMPL),
            });
            if container {
                self.walk(&c, me, o, ranks);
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
        let near = ["::super", "::crate", "::self"].iter().any(|p| path.starts_with(p));
        self.near_glob |= glob && near;
        let last = path.trim_end_matches("::self").rsplit("::").next().unwrap_or_default();
        let leaf = match t.rename() {
            Some(r) => r.name().map_or("_".into(), |n| n.text().to_string()),
            None => last.to_owned(),
        };
        let mut h = DefaultHasher::new();
        (&path, &leaf, public, glob).hash(&mut h);
        self.imported.extend([name(&leaf), name(last)]);
        if near {
            self.near.extend([name(&leaf), name(last)]);
        }
        self.uses.push(Use { leaf: name(&leaf), last: name(last), path: h.finish(), public, glob });
    }
    /// True if nothing distinguishes them.
    pub fn same(&self, o: &Table) -> bool {
        self.rows.len() == o.rows.len()
            && self.rows.iter().zip(&o.rows).all(|(a, b)| (a.key, a.sig, a.all) == (b.key, b.sig, b.all))
            && self.uses.iter().map(|u| u.path).eq(o.uses.iter().map(|u| u.path))
    }
    /// Innermost item at this place.
    pub fn at(&self, offset: u32) -> u32 {
        self.rows.iter().rposition(|r| r.start <= offset && offset < r.end).unwrap_or(0) as u32
    }
    pub fn keys(&self) -> HashMap<u64, u32> {
        self.rows.iter().enumerate().map(|(i, r)| (r.key, i as u32)).collect()
    }
}
/// True if two states of a crate, whose texts are the same but not the `cfg`, only differ by items added or removed and by
/// the bodies of functions: what uses the rest sees no difference, whatever the crate. The files that are not in one of the
/// states have an empty table there.
pub fn only_adds(files: &[(&Table, &Table)]) -> bool {
    let (mut gone, mut come) = (HashSet::new(), HashSet::new());
    let mut globs = [false; 2];
    for (a, b) in files {
        let (ka, kb) = (a.keys(), b.keys());
        let mut mine = [HashSet::new(), HashSet::new()];
        for (k, i) in &ka {
            let (x, Some(y)) = (&a.rows[*i as usize], kb.get(k).map(|i| &b.rows[*i as usize])) else { continue };
            // The value of a static is only read through it.
            if (x.sig != y.sig && x.kind != K::STATIC) || x.is_const && x.all != y.all {
                return false;
            }
        }
        for (t, other, set, glob) in [(a, &kb, &mut gone, 0), (b, &ka, &mut come, 1)] {
            for r in t.rows.iter().skip(1).filter(|r| !other.contains_key(&r.key)) {
                // The language itself looks at these, unless the type came or went with them.
                let with_type =
                    |h: Name| t.rows.iter().any(|x| is_type(x.kind) && x.name == h && !other.contains_key(&x.key));
                if r.about.as_ref().is_some_and(|i| {
                    i.of.is_some_and(|t| t == name("Drop") || t == name("Copy")) && !i.head.is_some_and(with_type)
                }) {
                    return false;
                }
                if t.rows.get(r.parent as usize).is_none_or(|p| !matches!(p.kind, K::IMPL | K::TRAIT))
                    && !matches!(r.kind, K::IMPL | K::MACRO_CALL)
                {
                    set.insert(r.name);
                }
                // It can make anything.
                if r.kind == K::MACRO_CALL {
                    set.extend(r.sig_ids.bare.iter().filter(|n| !common(**n)));
                }
            }
            let paths: HashSet<u64> = if glob == 0 { b } else { a }.uses.iter().map(|u| u.path).collect();
            for u in t.uses.iter().filter(|u| !paths.contains(&u.path)) {
                if u.glob {
                    globs[glob] = true;
                } else {
                    mine[glob].insert(u.leaf);
                    if u.public {
                        set.insert(u.leaf);
                    }
                }
            }
        }
        // An import, even private, reaches the modules of the file.
        if mine[0].iter().any(|n| mine[1].contains(n) || come.contains(n)) || mine[1].iter().any(|n| gone.contains(n)) {
            return false;
        }
    }
    // The same name now leads elsewhere.
    gone.is_disjoint(&come) && globs != [true; 2]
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
    /// Whoever these names lead to is concerned: aliases, constants, traits, re-exports, with the files that define them.
    names: Names,
    /// Same thing, but only outside the bodies: elsewhere, the call or the constant is known.
    outside: Names,
    /// Imports that only the modules of the crate can use in their turn: `use super::Name`.
    inner: Names,
    /// Their names lead to them without any import.
    macros: Names,
    pub scope: Scope,
    /// Items added: they can hide others for whoever imports `*`. If the file itself imports `*`, they are also in `names`:
    /// a path to this file led elsewhere.
    free: Names,
    /// Methods added and associated constants changed, the types that have them, and their trait if it is of the workspace.
    methods: HashMap<Name, HashSet<(Option<Name>, Option<Name>)>>,
    types: HashSet<Name>,
    traits: HashSet<Name>,
    /// All the types of the workspace, unless a module has the same name: `Type::NAME` does not lead to a free item.
    known: HashSet<Name>,
    /// All the types. A macro can make others.
    types_of: HashSet<Name>,
    files: HashMap<FileId, Local>,
    /// New dependencies of a crate.
    pub crates: HashMap<Crate, HashSet<Name>>,
}
/// Names, with the files where what they designate changed, and whether another crate can see it.
#[derive(Default)]
struct Names(HashMap<Name, HashMap<FileId, bool>>);
impl Names {
    fn add(&mut self, n: Name, f: FileId, public: bool) {
        *self.0.entry(n).or_default().entry(f).or_default() |= public;
    }
    fn has(&self, n: Name, f: FileId) -> bool {
        self.0.get(&n).is_some_and(|s| s.contains_key(&f))
    }
}
/// Crates of the files, by number, and those that each crate uses, itself included. A file that is not there can see and be
/// seen from everywhere; one without a crate belonged to one that is gone, which nothing can name any more.
#[derive(Default)]
pub struct Scope {
    pub crates: HashMap<FileId, Vec<u32>>,
    pub uses: Vec<HashSet<u32>>,
}
impl Scope {
    /// True if code of the file `f` can name what the file `from` defines.
    fn sees(&self, f: FileId, from: FileId, public: bool) -> bool {
        let (Some(a), Some(b)) = (self.crates.get(&f), self.crates.get(&from)) else { return true };
        a.iter().any(|a| b.iter().any(|b| a == b || public && self.uses[*a as usize].contains(b)))
    }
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

impl Diff {
    /// `old`: all the files of the old version. `new`: those whose text changed, empty if they are gone.
    pub fn new(old: &HashMap<FileId, &Table>, new: &HashMap<FileId, &Table>, scope: Scope) -> Diff {
        let mut d = Diff { scope, ..Default::default() };
        let (none, mut types, mut modules, mut traits) =
            (Table::default(), HashSet::new(), HashSet::new(), HashMap::<Name, Vec<Name>>::new());
        for t in old.values().chain(new.values()) {
            for r in &t.rows {
                if is_type(r.kind) {
                    types.insert(r.name);
                }
                if r.kind == K::MODULE {
                    modules.insert(r.name);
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
        d.known = types.difference(&modules).copied().collect();
        d.types_of = types.clone();
        for (f, b) in new.iter().map(|(f, b)| (f, *b)) {
            let a = old.get(f).copied().unwrap_or(&none);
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
                        d.types.extend(r.sig_ids.all().chain(r.ids.all()).filter(|n| types.contains(n)));
                    }
                }
                if both().any(|r| r.is_const) {
                    d.outside.add(r.name, *f, both().any(|r| r.public));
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
                        d.macros.add(r.name, *f, true);
                    }
                    K::TRAIT => {
                        d.names.add(r.name, *f, r.public);
                    }
                    K::IMPL => {
                        let i = r.about.as_ref().expect("impl");
                        let Some(tr) = i.of else { continue };
                        if let Some(m) = traits.get(&tr)
                            && x.is_none()
                        {
                            for m in m {
                                d.methods.entry(*m).or_default().insert((i.head, Some(tr)));
                            }
                        }
                        // Added, it only matters if the language itself, or the search for methods, looks at it. Removed, the
                        // code that used it depends on its methods, which are gone.
                        if moved && (x.is_none() || !i.gives) && (traits.contains_key(&tr) || plain(tr)) {
                            continue;
                        }
                        let mine: Vec<_> = both().flat_map(|r| r.sig_ids.all()).filter(|n| types.contains(n)).collect();
                        if mine.is_empty() {
                            d.traits.insert(tr);
                            d.macros.add(tr, *f, true);
                        }
                        d.types.extend(mine);
                    }
                    K::MACRO_CALL => {
                        for n in both().flat_map(|r| r.sig_ids.bare.iter()).copied().filter(|n| !common(*n)) {
                            if types.contains(&n) {
                                d.types.insert(n);
                            }
                            d.free.add(n, *f, true);
                            d.names.add(n, *f, true);
                            d.macros.add(n, *f, true);
                        }
                    }
                    // Those of an implementation are part of its signature.
                    K::TYPE_ALIAS if member => {}
                    K::FN | K::CONST if member => {
                        if r.kind == K::CONST {
                            d.outside.add(r.name, *f, true);
                            // `<T as Trait>::SIZE`, in a type, only names the trait.
                            if let Some(tr) = of.and_then(|i| i.of) {
                                d.traits.insert(tr);
                                d.types.extend(of.and_then(|i| i.head).filter(|h| types.contains(h)));
                            }
                        }
                        // Removed, the code that called it depends on it.
                        if x.is_none() || r.kind == K::CONST {
                            let tr = of.map_or(parent.map(|p| p.name), |i| i.of).filter(|t| traits.contains_key(t));
                            d.methods.entry(r.name).or_default().insert((of.and_then(|i| i.head), tr));
                        }
                    }
                    k => {
                        if matches!(k, K::TYPE_ALIAS | K::CONST) {
                            d.names.add(r.name, *f, r.public);
                        }
                        if k == K::STATIC {
                            d.outside.add(r.name, *f, r.public);
                        }
                        d.files.entry(*f).or_default().names.insert(r.name);
                        if x.is_none() {
                            d.free.add(r.name, *f, r.public);
                            if a.glob || b.glob {
                                d.names.add(r.name, *f, r.public);
                            }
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
                        t.rows.iter().any(|r| {
                            r.sig_ids.bare.binary_search(&u.leaf).is_ok() || r.ids.bare.binary_search(&u.leaf).is_ok()
                        })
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
                    if u.public && u.glob && !gone {
                        for r in old.get(f).copied().into_iter().chain([b]).flat_map(|t| &t.rows) {
                            d.free.add(r.name, *f, true);
                        }
                    }
                    if gone {
                        if u.public { &mut d.names } else { &mut d.inner }.add(u.leaf, *f, u.public);
                    } else {
                        d.free.add(u.leaf, *f, u.public);
                        if a.glob || b.glob {
                            d.names.add(u.leaf, *f, u.public);
                        }
                    }
                }
            }
        }
        // An alias of a changed alias also changes.
        let through: Vec<_> = old
            .iter()
            .flat_map(|(f, t)| t.rows.iter().map(move |r| (*f, *t, r)))
            .filter(|(_, t, r)| {
                matches!(r.kind, K::TYPE_ALIAS | K::CONST | K::MACRO_RULES | K::MACRO_DEF)
                    && t.rows.get(r.parent as usize).is_none_or(|p| !matches!(p.kind, K::IMPL | K::TRAIT))
                    && r.name != name("_")
            })
            .collect();
        let renamed: Vec<_> = old
            .iter()
            .flat_map(|(f, t)| t.uses.iter().map(move |u| (*f, u)))
            .filter(|(_, u)| u.leaf != u.last && !u.glob)
            .collect();
        loop {
            let is_macro = |r: &Row| matches!(r.kind, K::MACRO_RULES | K::MACRO_DEF);
            let mut more: Vec<(Name, FileId, bool, bool)> = through
                .iter()
                .filter(|(f, t, r)| {
                    if is_macro(r) {
                        // What a macro writes is looked for where it is called.
                        !d.macros.has(r.name, *f)
                            && r.sig_ids
                                .all()
                                .any(|n| [&d.names, &d.outside, &d.macros].iter().any(|s| d.anywhere(s, *f, &n)))
                    } else {
                        !d.names.has(r.name, *f) && d.reaches(*f, t, &r.sig_ids)
                    }
                })
                .map(|(f, _, r)| (r.name, *f, r.public, is_macro(r)))
                .collect();
            more.extend(
                renamed
                    .iter()
                    .filter(|(f, u)| !d.names.has(u.leaf, *f) && d.anywhere(&d.names, *f, &u.last))
                    .map(|(f, u)| (u.leaf, *f, u.public, false)),
            );
            if more.is_empty() {
                break;
            }
            for (n, f, public, is_macro) in more {
                if is_macro { &mut d.macros } else { &mut d.names }.add(n, f, public);
            }
        }
        d
    }
    /// True if these names can lead to an item of the set, outside implementations.
    fn free_in(&self, ids: &Ids, set: impl Fn(&Name) -> bool) -> bool {
        ids.bare.iter().any(&set)
            || ids.path.iter().any(|(q, n)| set(n) && !self.known.contains(q) && *q != name("Self"))
    }
    /// True if this name can designate one of these items in the file `f`.
    fn anywhere(&self, set: &Names, f: FileId, n: &Name) -> bool {
        set.0.get(n).is_some_and(|s| s.iter().any(|(from, public)| self.scope.sees(f, *from, *public)))
    }
    /// True if a `*` can bring one of the items added or removed.
    fn brought(&self, f: FileId, t: &Table, n: &Name) -> bool {
        t.glob
            && self.free.0.get(n).is_some_and(|s| {
                s.iter().any(|(from, public)| (*public || t.near_glob) && self.scope.sees(f, *from, *public))
            })
    }
    /// Same thing, for a name that is alone: it comes from the file itself or from its imports.
    fn alone(&self, set: &Names, f: FileId, t: &Table, n: &Name) -> bool {
        set.has(*n, f) || (t.glob || t.imported.contains(n)) && self.anywhere(set, f, n)
    }
    /// True if these names lead to something that acts wherever it is written.
    fn named(&self, f: FileId, t: &Table, ids: &Ids) -> bool {
        self.free_in(ids, |n| self.anywhere(&self.macros, f, n))
            || ids
                .bare
                .iter()
                .any(|n| self.alone(&self.names, f, t, n) || t.near.contains(n) && self.anywhere(&self.inner, f, n))
            || ids.path.iter().any(|(q, n)| {
                !self.known.contains(q)
                    && *q != name("Self")
                    && (self.anywhere(&self.names, f, n) || self.anywhere(&self.inner, f, n))
            })
    }
    /// True if what these names tell from the outside changed.
    fn reaches(&self, f: FileId, t: &Table, ids: &Ids) -> bool {
        self.named(f, t, ids)
            || ids.bare.iter().any(|n| self.alone(&self.outside, f, t, n))
            || ids.members().any(|n| self.anywhere(&self.outside, f, &n))
    }
    /// Types on which this method, called by an item, changed. That of a trait is only found where the trait is named.
    fn heads(&self, t: &Table, r: &Row, n: Name) -> impl Iterator<Item = Option<Name>> {
        let named = move |tr: &Name| {
            t.glob
                || t.imported.contains(tr)
                || r.sig_ids.all().chain(r.ids.all()).any(|x| x == *tr)
                || t.rows.iter().any(|r| r.kind == K::TRAIT && r.name == *tr)
        };
        self.methods
            .get(&n)
            .into_iter()
            .flatten()
            .filter(move |x| x.1.as_ref().is_none_or(named))
            .map(|x| x.0.filter(|h| self.types_of.contains(h)))
    }
    /// Methods added, with the types that have them and their trait.
    pub fn methods(&self) -> impl Iterator<Item = (Name, Option<Name>, Option<Name>)> {
        self.methods.iter().flat_map(|(m, on)| on.iter().map(|x| (*m, x.0, x.1)))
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
            if self.reaches(f, old, &p.sig_ids) {
                return LOST;
            }
            at = p.parent;
        }
        if is_type(r.kind) && self.types.contains(&r.name) || r.kind == K::TRAIT && self.traits.contains(&r.name) {
            return LOST;
        }
        // Its own name does not make an item depend on itself.
        let scope = |ids: &Ids| {
            self.free_in(ids, |n| {
                *n != r.name
                    && (local.is_some_and(|l| l.names.contains(n))
                        || self.brought(f, old, n)
                        || krates.iter().any(|k| self.crates.get(k).is_some_and(|s| s.contains(n))))
            })
        };
        fate.sig = scope(&r.sig_ids) || local.is_some_and(|l| l.whole) && r.kind != K::FN;
        fate.body |= fate.sig || scope(&r.ids) || self.named(f, old, &r.ids) || local.is_some_and(|l| l.whole);
        if fate.body {
            return fate;
        }
        let mut heads: HashSet<Option<Name>> = HashSet::new();
        for n in r.sig_ids.members().chain(r.ids.members()) {
            heads.extend(self.heads(old, r, n));
        }
        if heads.contains(&None) {
            fate.body = true;
        } else {
            fate.heads = heads.into_iter().flatten().collect();
        }
        fate
    }
}
pub fn refs(t: &HashMap<FileId, Table>) -> HashMap<FileId, &Table> {
    t.iter().map(|(f, t)| (*f, t)).collect()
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
        let d = Diff::new(&refs(&a), &refs(&b), Scope::default());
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
    fn added_over_a_glob() {
        // `crate::b::x` led to what the `*` of `b` gives.
        let user = "fn f() { crate::b::x() } fn g() { crate::b::y() }";
        let b = "pub use crate::c::*;";
        assert_eq!(fates(&[user, b], &[user, &format!("{b} pub fn x() {{}}")], &["f", "g"]), "bn");
        assert_eq!(fates(&[user, b], &[user, &format!("{b} pub use crate::d::x;")], &["f", "g"]), "bn");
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
    fn what_speaks_of_tests() {
        for t in ["#[cfg(test)] mod a;", "cfg!( test )", "#[cfg_attr(any(x, test), y)]", "#[cfg(not(all(test, unix)))]"]
        {
            assert!(speaks_of_tests(t), "{t}");
        }
        for t in ["#[test] fn a() {}", "#[cfg(unix)] mod test;", "cfg(feature = \"tests\")", "let cfg = test;"] {
            assert!(!speaks_of_tests(t), "{t}");
        }
    }
    #[test]
    fn options() {
        let cfg = |features: &[&str]| {
            let mut c = CfgOptions::default();
            for f in features {
                c.insert_key_value(intern::Symbol::intern("feature"), intern::Symbol::intern(f));
            }
            c
        };
        let (a, b) = (cfg(&["io", "net"]), cfg(&["io"]));
        let only = |text: &str| {
            let mut w = HashMap::new();
            wrappers(text, &mut w);
            let t = [&a, &b].map(|c| Table::with(text, &Options { cfg: Some(c), wrappers: w.clone() }));
            (t[0].same(&t[1]), only_adds(&[(&t[0], &t[1])]))
        };
        assert_eq!(only("#[cfg(feature = \"io\")] struct S; #[cfg(not(feature = \"other\"))] fn f() {}"), (true, true));
        assert_eq!(
            only(
                "struct S; #[cfg(any(feature = \"net\", unix))] impl S { fn f() {} } #[cfg(feature = \"net\")] pub mod x;"
            ),
            (false, true)
        );
        assert_eq!(only("struct S { #[cfg(all(feature = \"net\", feature = \"io\"))] a: u8 }"), (false, false));
        assert_eq!(only("fn f() { if cfg!(feature = \"net\") { 1 } else { 2 } }"), (false, true));
        assert_eq!(only("const fn f() { if cfg!(feature = \"net\") { 1 } else { 2 } }"), (false, false));
        assert_eq!(only("#[cfg_attr(feature = \"net\", repr(C))] struct S;"), (false, false));
        assert_eq!(
            only("#[cfg(feature = \"net\")] type A = u8; #[cfg(not(feature = \"net\"))] use b::A;"),
            (false, false)
        );
        assert_eq!(
            only("#[cfg(feature = \"net\")] type A = u8; #[cfg(not(feature = \"net\"))] pub use b::A;"),
            (false, false)
        );
        assert_eq!(
            only("struct S; #[cfg(feature = \"net\")] impl Drop for S { fn drop(&mut self) {} }"),
            (false, false)
        );
        assert_eq!(
            only(
                "#[cfg(feature = \"net\")] struct S; #[cfg(feature = \"net\")] impl Drop for S { fn drop(&mut self) {} }"
            ),
            (false, true)
        );
        assert_eq!(
            only(
                "macro_rules! cfg_net { ($($item:item)*) => { $( #[cfg(feature = \"net\")] #[cfg_attr(docsrs, doc(cfg(feature = \"net\")))] $item )* } } cfg_net! { pub mod net; }"
            ),
            (false, true)
        );
        assert_eq!(only("cfg_other! { #[cfg(feature = \"net\")] struct S; }"), (false, false));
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
        // The import of a parent module, even private.
        let (a, b) = (
            "use super::One; use x::Two; fn f() { One::go() } fn g() { Two::go() } fn h() { super::Two::go() }",
            "use x::One; use x::Two;",
        );
        assert_eq!(fates(&[a, b], &[a, "use y::One; use y::Two;"], &["f", "g", "h"]), "bnb");
        // A new item hides what a `*` brought.
        let a = "use crate::b::*; fn f() { go() } fn g() { stop() }";
        assert_eq!(fates(&[a, ""], &[a, "pub fn go() {}"], &["f", "g"]), "bn");
    }
    #[test]
    fn implementations() {
        let (a, b) = (
            "use crate::b::Go; fn f(s: S) { s.go() } fn g(s: S) { s.stop() } struct S; struct T;",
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
