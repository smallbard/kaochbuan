//! Chargement d'un projet Cargo dans rust-analyzer, et retouches de ses sources.
use std::path::Path;

use base_db::{SourceDatabase, relevant_crates};
use ide_db::{ChangeWithProcMacros, RootDatabase};
use load_cargo::{LoadCargoConfig, ProcMacroServerChoice, load_workspace_at};
use project_model::{CargoConfig, RustLibSource};
use syntax::{AstNode, Edition, NodeOrToken, SourceFile, SyntaxKind, SyntaxNode, TextRange, ast::{self, HasAttrs}};

/// Même périmètre que `cargo build` : ni tests, ni cibles annexes.
pub fn load(project: &Path) -> anyhow::Result<(RootDatabase, vfs::Vfs, Option<impl Sized>)> {
    let config = CargoConfig { sysroot: Some(RustLibSource::Discover), all_targets: false, set_test: false, ..Default::default() };
    let load = LoadCargoConfig { load_out_dirs_from_check: true, with_proc_macro_server: ProcMacroServerChoice::Sysroot, prefill_caches: false, num_worker_threads: 1, proc_macro_processes: 1 };
    let (mut db, vfs, macros) = load_workspace_at(project, &config, &load, &|_| ())?;
    let mut change = ChangeWithProcMacros::default();
    let mut any = false;
    for (file, _) in vfs.iter() {
        if !vfs.exists(file) { continue; }
        let text = db.file_text(file).text(&db);
        if let Some(t) = fix(&db, file, text) { change.change_file(file, Some(t)); any = true; }
    }
    if any { db.apply_change(change); }
    Ok((db, vfs, macros))
}

/// Un `#[cfg]` devant un élément de `vec![…]` est mal rattaché par rust-analyzer : il ne porte que sur le début
/// de l'expression. On efface donc nous-mêmes les éléments inactifs, sans changer aucune position.
pub fn fix(db: &dyn SourceDatabase, file: vfs::FileId, text: &str) -> Option<String> {
    if !text.contains("#[cfg(") || !text.contains("vec![") { return None; }
    let krate = *relevant_crates(db, file).first()?;
    let tree = SourceFile::parse(text, Edition::CURRENT).tree();
    let mut cuts = vec![];
    for m in tree.syntax().descendants().filter_map(ast::MacroCall::cast) {
        if m.path().is_none_or(|p| p.syntax().text() != "vec") { continue; }
        let Some(t) = m.token_tree() else { continue };
        elements(t.syntax(), &|p| active(p, krate.cfg_options(db)), &mut cuts);
    }
    if cuts.is_empty() { return None; }
    let mut out = text.as_bytes().to_vec();
    for r in cuts { for b in &mut out[usize::from(r.start())..usize::from(r.end())] { if *b != b'\n' { *b = b' '; } } }
    String::from_utf8(out).ok()
}
fn active(attr: &str, options: &cfg::CfgOptions) -> bool {
    let f = SourceFile::parse(&format!("{attr} fn f() {{}}"), Edition::CURRENT).tree();
    let cfg = f.syntax().descendants().find_map(ast::Fn::cast).and_then(|f| f.attrs().next()).and_then(|a| match a.meta() { Some(ast::Meta::CfgMeta(m)) => m.cfg_predicate(), _ => None });
    cfg.is_none_or(|c| options.check(&cfg::CfgExpr::parse_from_ast(c)) != Some(false))
}
fn elements(t: &SyntaxNode, active: &dyn Fn(&str) -> bool, cuts: &mut Vec<TextRange>) {
    let kids: Vec<_> = t.children_with_tokens().filter(|k| !k.kind().is_trivia()).collect();
    let mut start = 1;
    while start < kids.len().saturating_sub(1) {
        let end = (start..kids.len() - 1).find(|i| kids[*i].kind() == SyntaxKind::COMMA).unwrap_or(kids.len() - 2);
        let mut i = start;
        while i < end && kids[i].kind() == SyntaxKind::POUND && let NodeOrToken::Node(a) = &kids[i + 1] {
            let text = a.text().to_string();
            if !text.starts_with("[cfg(") { break; }
            if active(&format!("#{text}")) { cuts.push(TextRange::new(kids[i].text_range().start(), a.text_range().end())); }
            else { cuts.push(TextRange::new(kids[start].text_range().start(), kids[end].text_range().end())); break; }
            i += 2;
        }
        start = end + 1;
    }
}
