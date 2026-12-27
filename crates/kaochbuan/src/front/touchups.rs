//! Touch-ups of the sources, for what rust-analyzer reads differently from rustc.
use base_db::{SourceDatabase, relevant_crates};
use syntax::{
    AstNode, Edition, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, TextRange,
    ast::{self, HasAttrs},
};

/// A `#[cfg]` before an element of `vec![…]` is badly attached by rust-analyzer: it only applies to the beginning
/// of the expression. We therefore erase the inactive elements ourselves, without changing any position.
pub fn fix(db: &dyn SourceDatabase, file: vfs::FileId, text: &str) -> Option<String> {
    if !text.contains("#[cfg(") || !text.contains("vec![") {
        return None;
    }
    let krate = *relevant_crates(db, file).first()?;
    let tree = SourceFile::parse(text, Edition::CURRENT).tree();
    let mut cuts = vec![];
    // By the tokens: a `vec!` inside another macro is not a call in the tree.
    for t in tree.syntax().descendants().filter_map(ast::TokenTree::cast) {
        let mut before = std::iter::successors(t.syntax().first_token(), |t| t.prev_token())
            .skip(1)
            .filter(|t| !t.kind().is_trivia());
        if before.next().is_none_or(|t| t.kind() != SyntaxKind::BANG) || before.next().is_none_or(|t| t.text() != "vec")
        {
            continue;
        }
        elements(t.syntax(), &|p| active(p, krate.cfg_options(db)), &mut cuts);
    }
    if cuts.is_empty() {
        return None;
    }
    let mut out = text.as_bytes().to_vec();
    for r in cuts {
        for b in &mut out[usize::from(r.start())..usize::from(r.end())] {
            if *b != b'\n' {
                *b = b' ';
            }
        }
    }
    String::from_utf8(out).ok()
}
fn active(attr: &str, options: &cfg::CfgOptions) -> bool {
    let f = SourceFile::parse(&format!("{attr} fn f() {{}}"), Edition::CURRENT).tree();
    let cfg =
        f.syntax().descendants().find_map(ast::Fn::cast).and_then(|f| f.attrs().next()).and_then(|a| match a.meta() {
            Some(ast::Meta::CfgMeta(m)) => m.cfg_predicate(),
            _ => None,
        });
    cfg.is_none_or(|c| options.check(&cfg::CfgExpr::parse_from_ast(c)) != Some(false))
}
fn elements(t: &SyntaxNode, active: &dyn Fn(&str) -> bool, cuts: &mut Vec<TextRange>) {
    let kids: Vec<_> = t.children_with_tokens().filter(|k| !k.kind().is_trivia()).collect();
    let mut start = 1;
    while start < kids.len().saturating_sub(1) {
        let end = (start..kids.len() - 1).find(|i| kids[*i].kind() == SyntaxKind::COMMA).unwrap_or(kids.len() - 2);
        let mut i = start;
        while i < end
            && kids[i].kind() == SyntaxKind::POUND
            && let NodeOrToken::Node(a) = &kids[i + 1]
        {
            let text = a.text().to_string();
            if !text.starts_with("[cfg(") {
                break;
            }
            if active(&format!("#{text}")) {
                cuts.push(TextRange::new(kids[i].text_range().start(), a.text_range().end()));
            } else {
                cuts.push(TextRange::new(kids[start].text_range().start(), kids[end].text_range().end()));
                break;
            }
            i += 2;
        }
        start = end + 1;
    }
}
