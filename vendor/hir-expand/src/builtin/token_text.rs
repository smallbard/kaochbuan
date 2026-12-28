//! kaochbuan: the text that `stringify!` and `assert!` give, with the spaces that rustc puts (`rustc_ast_pretty`).
use base_db::SourceDatabase;
use span::{Edition, Span};
use syntax::{
    AstNode, Direction, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, SyntaxToken, T, TextRange, TextSize,
    ast,
};

use crate::{
    EditionedFileId, MacroCallId, MacroDefKind, resolve_span,
    tt::{self, TtElement, TtIter},
};

/// What rustc remembers of the space after a token.
#[derive(Clone, Copy, PartialEq)]
enum Spacing {
    /// Nothing is known, or there was a space: the two neighbours decide.
    Alone,
    Joint,
}
enum Kind {
    Punct,
    Ident,
    Other,
    /// Its delimiters are empty if it is only the trace of `$e`.
    Group(&'static str, &'static str, Vec<Item>),
}
struct Item {
    text: String,
    kind: Kind,
    spacing: Spacing,
    /// Of the tokens that come straight from a file.
    start: Option<(EditionedFileId, TextSize)>,
    end: Option<(EditionedFileId, TextSize)>,
    /// The `macro_rules!` that wrote it.
    from: Option<MacroCallId>,
}
impl Item {
    fn is_punct(&self) -> bool {
        matches!(self.kind, Kind::Punct)
    }
    fn is_ident(&self) -> bool {
        matches!(self.kind, Kind::Ident)
    }
}
/// Where a token gets its spacing from.
#[derive(Clone, Copy, PartialEq)]
enum Origin {
    File,
    /// The rule of a `macro_rules!`: rustc does not look at the spaces there.
    Rule,
    /// A procedural macro only keeps the spacing of the punctuation.
    ProcMacro,
}

const OPERATORS: [&str; 25] = [
    "<<=", ">>=", "...", "..=", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/=", "%=", "^=",
    "&=", "|=", "..", "::", "->", "<-", "=>",
];

struct Reader<'a> {
    db: &'a dyn SourceDatabase,
    /// The macros around, from the inside out, and whether they are procedural.
    around: Vec<(MacroCallId, bool)>,
}
impl Reader<'_> {
    fn origin(&self, span: Span) -> Origin {
        // Everything that a procedural macro gives has gone through it, except what the macros that it calls wrote.
        let writer = span.ctx.outer_expn(self.db).map(MacroCallId::from);
        let since = self.around.iter().take_while(|(m, _)| Some(*m) != writer).any(|m| m.1);
        match writer {
            Some(m) if since || matches!(m.loc(self.db).def.kind, MacroDefKind::ProcMacro(..)) => Origin::ProcMacro,
            None if since => Origin::ProcMacro,
            Some(_) => Origin::Rule,
            None => Origin::File,
        }
    }
    fn place(&self, span: Span) -> [Option<(EditionedFileId, TextSize)>; 2] {
        if self.origin(span) != Origin::File {
            return [None; 2];
        }
        let at = resolve_span(self.db, span);
        [Some((at.file_id, at.range.start())), Some((at.file_id, at.range.end()))]
    }
    /// The source at this position, after this delimiter if it is really there.
    fn after(&self, span: Span, delimiter: &str) -> Option<&str> {
        let at = resolve_span(self.db, span);
        let text = self.db.file_text(at.file_id.file_id(self.db)).text(self.db);
        text.get(at.range.start().into()..)?.strip_prefix(delimiter)
    }
    /// rustc keeps what follows a delimiter written in the rule of a `macro_rules!`.
    fn is_tight(&self, span: Span, delimiter: &str) -> bool {
        let spaced = |t: &str| t.starts_with(char::is_whitespace) || t.starts_with("//") || t.starts_with("/*");
        self.origin(span) == Origin::Rule && self.after(span, delimiter).is_some_and(|t| !spaced(t))
    }
    /// rust-analyzer puts parentheses around `$e`, with the position of this name.
    fn is_added(&self, open: Span, delimiter: &str) -> bool {
        if delimiter.is_empty() {
            return true;
        }
        self.origin(open) == Origin::Rule && self.after(open, delimiter).is_none()
    }
    fn read(&self, tokens: TtIter<'_>) -> Vec<Item> {
        let tokens: Vec<_> = tokens.collect();
        let punct = |i: usize| match tokens.get(i) {
            Some(TtElement::Leaf(tt::Leaf::Punct(p))) => Some(*p),
            _ => None,
        };
        let (mut out, mut i) = (Vec::<Item>::new(), 0);
        while let Some(token) = tokens.get(i) {
            i += 1;
            let new = |text: String, kind, first: Span, last: Span| {
                let ([start, _], [_, end]) = (self.place(first), self.place(last));
                let rule = self.origin(first) == Origin::Rule;
                let from = first.ctx.outer_expn(self.db).filter(|_| rule).map(MacroCallId::from);
                Item { text, kind, spacing: Spacing::Alone, start, end, from }
            };
            out.push(match token {
                TtElement::Subtree(s, inside) => {
                    let d = s.delimiter;
                    let (open, close) = d.kind.display_open_close();
                    let (open, close) = if self.is_added(d.open, open) { ("", "") } else { (open, close) };
                    let mut inside = self.read(inside.clone());
                    // Braces have a space on both sides, or none, according to what follows the first one.
                    let [_, end] = self.place(d.open);
                    let tight = self.is_tight(d.open, open)
                        || end.is_some() && inside.first().is_some_and(|i| i.start == end);
                    if open == "{" && !tight && !inside.is_empty() {
                        let space = || Item { spacing: Spacing::Joint, ..new(" ".into(), Kind::Other, d.open, d.open) };
                        inside.insert(0, space());
                        inside.last_mut().expect("not empty").spacing = Spacing::Joint;
                        inside.push(space());
                    }
                    let mut group = new(String::new(), Kind::Group(open, close, inside), d.open, d.close);
                    if open.is_empty() {
                        (group.start, group.end) = (None, None);
                    } else if self.is_tight(d.close, close) {
                        group.spacing = Spacing::Joint;
                    }
                    group
                }
                TtElement::Leaf(tt::Leaf::Punct(p)) if p.char == '\'' => match tokens.get(i) {
                    Some(TtElement::Leaf(tt::Leaf::Ident(name))) => {
                        i += 1;
                        new(format!("'{name}"), Kind::Other, p.span, name.span)
                    }
                    _ => new("'".into(), Kind::Punct, p.span, p.span),
                },
                TtElement::Leaf(tt::Leaf::Punct(p)) => {
                    let (mut text, mut last) = (p.char.to_string(), *p);
                    while let Some(next) = punct(i).filter(|_| last.spacing == tt::Spacing::Joint) {
                        let longer = format!("{text}{}", next.char);
                        // Each one also starts with a shorter one, as `..=` with `..`.
                        if !OPERATORS.contains(&&*longer) {
                            break;
                        }
                        (text, last, i) = (longer, next, i + 1);
                    }
                    let joint = last.spacing == tt::Spacing::Joint
                        && punct(i).is_some_and(|p| p.char != '\'')
                        && self.origin(last.span) == Origin::ProcMacro;
                    let mut item = new(text, Kind::Punct, p.span, last.span);
                    if joint {
                        item.spacing = Spacing::Joint;
                    }
                    item
                }
                TtElement::Leaf(l @ tt::Leaf::Ident(_)) => new(l.to_string(), Kind::Ident, *l.span(), *l.span()),
                TtElement::Leaf(l) => new(l.to_string(), Kind::Other, *l.span(), *l.span()),
            });
        }
        for i in 1..out.len() {
            if out[i - 1].end.is_some() && out[i - 1].end == out[i].start {
                out[i - 1].spacing = Spacing::Joint;
            }
        }
        out
    }
}

fn is_reserved(ident: &str) -> bool {
    ident == "_" || SyntaxKind::from_keyword(ident, Edition::CURRENT).is_some_and(|k| k.is_keyword(Edition::CURRENT))
}
/// `space_between` of rustc.
fn space_between(a: &Item, b: &Item) -> bool {
    // `$name!(…)`: rustc then no longer sees a simple identifier.
    let given = a.from != b.from && b.from.is_some();
    match (&a.kind, &*a.text, &b.kind, &*b.text) {
        (Kind::Punct, ".", ..) if !b.is_punct() => false,
        (Kind::Punct, "$", Kind::Ident, _) => false,
        (_, _, Kind::Punct, "," | ";" | ".") if !a.is_punct() => false,
        (Kind::Ident, name, Kind::Punct, "!") => given || is_reserved(name),
        (Kind::Ident, name, Kind::Group("(", ..), _) => {
            given || !matches!(name, "fn" | "Self" | "pub") && is_reserved(name)
        }
        (Kind::Punct, "#", Kind::Group("[", ..), _) => false,
        _ => true,
    }
}
/// `added`: the positions of the parentheses that come from `$e`, if they have to be written.
fn write(items: &[Item], out: &mut String, added: &mut Option<Vec<TextSize>>) {
    for (i, item) in items.iter().enumerate() {
        match &item.kind {
            Kind::Group(open, close, inside) => {
                let trace = added.as_mut().filter(|_| open.is_empty() && inside.len() > 1);
                let (open, close) = if trace.is_some() { ("(", ")") } else { (*open, *close) };
                if let Some(added) = trace {
                    added.push(TextSize::of(&**out));
                }
                out.push_str(open);
                write(inside, out, added);
                out.push_str(close);
            }
            _ => out.push_str(&item.text),
        }
        let space = |next: &Item| match item.spacing {
            Spacing::Alone => space_between(item, next),
            Spacing::Joint => item.is_ident() && next.is_ident(),
        };
        if items.get(i + 1).is_some_and(space) {
            out.push(' ');
        }
    }
}

/// The text of `stringify!`.
pub(super) fn tokens(db: &dyn SourceDatabase, id: MacroCallId, tt: tt::TokenTreesView<'_>) -> String {
    text(db, id, tt, &mut None)
}
fn text(
    db: &dyn SourceDatabase,
    id: MacroCallId,
    tt: tt::TokenTreesView<'_>,
    added: &mut Option<Vec<TextSize>>,
) -> String {
    let mut file = id.loc(db).kind.file_id();
    let mut around = vec![];
    while let Some(m) = file.macro_file() {
        let loc = m.loc(db);
        around.push((m, matches!(loc.def.kind, MacroDefKind::ProcMacro(..))));
        file = loc.kind.file_id();
    }
    let mut out = String::new();
    write(&Reader { db, around }.read(tt.iter()), &mut out, added);
    out
}

/// The text of an expression, that rustc writes again from its tree: only the macro calls keep their spaces.
pub(super) fn expression(db: &dyn SourceDatabase, id: MacroCallId, tt: tt::TokenTreesView<'_>) -> String {
    let mut added = Some(vec![]);
    let text = text(db, id, tt, &mut added);
    let before = "const _: () = ";
    let file = SourceFile::parse(&format!("{before}{text};"), Edition::CURRENT);
    let range = TextRange::at(TextSize::of(before), TextSize::of(&*text));
    let body = file.tree().syntax().descendants().find(|n| n.text_range() == range && ast::Expr::can_cast(n.kind()));
    let Some(body) = body.filter(|_| file.errors().is_empty()) else {
        return tokens(db, id, tt);
    };
    let is_added = |n: &SyntaxNode| {
        let at = n.text_range().start() - range.start();
        added.iter().flatten().any(|a| *a == at) && n.first_token().is_some_and(|t| t.kind() == T!['('])
    };
    let mut out = String::new();
    let mut last: Option<SyntaxToken> = None;
    let mut spaced = false;
    for t in body.descendants_with_tokens().filter_map(NodeOrToken::into_token) {
        if t.kind() == SyntaxKind::WHITESPACE {
            spaced = true;
            continue;
        }
        let useless = matches!(t.kind(), T!['('] | T![')'])
            && t.parent().is_some_and(|p| match p.kind() {
                SyntaxKind::PAREN_EXPR => is_added(&p) && !needs_parentheses(&p, &is_added),
                _ => is_added(&p) && p.first_token().is_some_and(|f| f.text_range().start() == p.text_range().start()),
            });
        if useless || is_last_comma(&t) {
            continue;
        }
        if let Some(a) = &last {
            let within = |t: &SyntaxToken| t.parent_ancestors().any(|n| n.kind() == SyntaxKind::TOKEN_TREE);
            let space = if within(a) && within(&t) { spaced } else { space_in_tree(a, &t) };
            // The last arm of a `match` also has its comma.
            if t.kind() == T!['}'] && t.parent().is_some_and(|p| p.kind() == SyntaxKind::MATCH_ARM_LIST) {
                let block = a.kind() == T!['}'] && a.parent().is_some_and(|p| p.kind() == SyntaxKind::STMT_LIST);
                if !block && !matches!(a.kind(), T![,] | T!['{']) {
                    out.push(',');
                }
            }
            if space {
                out.push(' ');
            }
        }
        out.push_str(t.text());
        (last, spaced) = (Some(t), false);
    }
    out
}
/// `(a + b) * c`, but `a + b == c`.
fn needs_parentheses(paren: &SyntaxNode, is_added: &dyn Fn(&SyntaxNode) -> bool) -> bool {
    let is_trace = |n: &SyntaxNode| n.kind() == SyntaxKind::PAREN_EXPR && is_added(n);
    let Some(inside) = paren.descendants().find(|n| ast::Expr::can_cast(n.kind()) && !is_trace(n)) else { return true };
    // Of two such pairs, the inner one is enough.
    let Some(outside) = paren.ancestors().skip(1).find(|n| !is_trace(n)) else { return false };
    if paren.children().any(|n| is_trace(&n)) {
        return false;
    }
    let child = paren.ancestors().take_while(|n| *n != outside).last();
    use ast::{BinaryOp as B, LogicOp as L};
    let binary = |n: &SyntaxNode| ast::BinExpr::cast(n.clone()).and_then(|b| b.op_kind());
    let level = |op: B| match op {
        B::Assignment { .. } => 0,
        B::LogicOp(L::Or) => 1,
        B::LogicOp(L::And) => 2,
        B::CmpOp(_) => 3,
        B::ArithOp(a) => match a {
            ast::ArithOp::BitOr => 4,
            ast::ArithOp::BitXor => 5,
            ast::ArithOp::BitAnd => 6,
            ast::ArithOp::Shl | ast::ArithOp::Shr => 7,
            ast::ArithOp::Add | ast::ArithOp::Sub => 8,
            _ => 9,
        },
    };
    // `as` binds more than the operators, the prefixes more than `as`, and what follows an expression more than all.
    let inner = match inside.kind() {
        SyntaxKind::BIN_EXPR => binary(&inside).map_or(0, level),
        SyntaxKind::RANGE_EXPR | SyntaxKind::CLOSURE_EXPR | SyntaxKind::RETURN_EXPR | SyntaxKind::BREAK_EXPR => 0,
        SyntaxKind::CAST_EXPR => 10,
        SyntaxKind::PREFIX_EXPR | SyntaxKind::REF_EXPR => 11,
        _ => 12,
    };
    let first = outside.children().next().as_ref() == child.as_ref();
    match outside.kind() {
        SyntaxKind::BIN_EXPR => {
            let outer = binary(&outside).map_or(0, level);
            inner < outer || inner == outer && (!first || outer == 3)
        }
        SyntaxKind::CAST_EXPR => inner < 10,
        SyntaxKind::PREFIX_EXPR | SyntaxKind::REF_EXPR => inner < 11,
        SyntaxKind::METHOD_CALL_EXPR
        | SyntaxKind::FIELD_EXPR
        | SyntaxKind::TRY_EXPR
        | SyntaxKind::AWAIT_EXPR
        | SyntaxKind::CALL_EXPR
        | SyntaxKind::INDEX_EXPR => first && inner < 12,
        SyntaxKind::RANGE_EXPR => inner == 0,
        _ => false,
    }
}
/// The comma of `f(a, b,)`, which the tree does not keep.
fn is_last_comma(t: &SyntaxToken) -> bool {
    let Some(parent) = t.parent().filter(|_| t.kind() == T![,]) else { return false };
    let mut after = t.siblings_with_tokens(Direction::Next).skip(1).filter(|n| n.kind() != SyntaxKind::WHITESPACE);
    let closes = after.next().is_some_and(|n| matches!(n.kind(), T![')'] | T![']'] | T![>] | T!['}']));
    let one = || parent.children().count() == 1;
    closes
        && match parent.kind() {
            SyntaxKind::TUPLE_EXPR | SyntaxKind::TUPLE_PAT | SyntaxKind::TUPLE_TYPE => !one(),
            k => k != SyntaxKind::TOKEN_TREE && k != SyntaxKind::MATCH_ARM,
        }
}
fn space_in_tree(a: &SyntaxToken, b: &SyntaxToken) -> bool {
    use SyntaxKind::*;
    let within = |t: &SyntaxToken, kinds: &[SyntaxKind]| t.parent().is_some_and(|p| kinds.contains(&p.kind()));
    let generics = [GENERIC_ARG_LIST, GENERIC_PARAM_LIST, PATH_SEGMENT, TYPE_ANCHOR];
    let ranges = [RANGE_EXPR, RANGE_PAT, REST_PAT, RECORD_EXPR_FIELD_LIST];
    match (a.kind(), b.kind()) {
        (T!['('] | T!['['] | T![.] | T![#] | T![::], _) => false,
        (_, T![')'] | T![']'] | T![,] | T![;] | T![?] | T![.] | T![:]) => false,
        (T!['{'], T!['}']) => false,
        (_, T![::]) => within(b, &[PATH_SEGMENT]) && !within(a, &generics) && a.kind() != T![&],
        // What applies to the operand that follows.
        (T![!] | T![-] | T![*], _) if within(a, &[PREFIX_EXPR, PTR_TYPE, LITERAL_PAT]) => false,
        (T![&], _) if within(a, &[REF_EXPR, REF_PAT, REF_TYPE]) => false,
        (T![..] | T![..=], _) if within(a, &ranges) => false,
        (_, T![..] | T![..=]) if within(b, &ranges[..2]) => begins(b),
        (T![<], _) if within(a, &generics) => false,
        (_, T![>]) if within(b, &generics) => false,
        (_, T![<]) if within(b, &[GENERIC_ARG_LIST, GENERIC_PARAM_LIST]) => false,
        // `|x| …`
        (T![|], _) if within(a, &[PARAM_LIST]) && a.parent().is_some_and(|p| p.first_token().as_ref() == Some(a)) => {
            false
        }
        (_, T![|]) if within(b, &[PARAM_LIST]) => begins(b),
        (_, T!['(']) => {
            !(within(b, &[ARG_LIST, PARAM_LIST, PARENTHESIZED_ARG_LIST, TUPLE_STRUCT_PAT]) || within(a, &[MACRO_CALL]))
        }
        (_, T!['[']) => !(within(b, &[INDEX_EXPR]) || within(a, &[MACRO_CALL])),
        (_, T![!]) => !within(b, &[MACRO_CALL]),
        _ => true,
    }
}
/// Is it the first token of its node?
fn begins(t: &SyntaxToken) -> bool {
    t.parent().is_some_and(|p| p.first_token().as_ref() == Some(t))
}
