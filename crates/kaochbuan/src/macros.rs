//! Macros procédurales, par le serveur de rust-analyzer. Chaque processus a le sien : après un `fork`, le tuyau
//! hérité servirait à plusieurs processus à la fois. Il n'est relancé que si une macro doit être développée.
use std::{sync::{Arc, Mutex}, time::SystemTime};

use base_db::{Env, ProcMacroLoadingError, SourceDatabase};
use hir_expand::{proc_macro::{ProcMacro, ProcMacroExpander, ProcMacroExpansionError, ProcMacroLoadResult}, tt::TopSubtree};
use proc_macro_api::client::ProcMacroClient;
use span::Span;
use vfs::{AbsPath, AbsPathBuf};

/// De quoi lancer le serveur.
#[derive(Debug)]
pub struct Server { pub path: AbsPathBuf, pub env: rustc_hash::FxHashMap<String, Option<String>>, pub version: Option<semver::Version> }
static RUNNING: Mutex<Option<(u32, AbsPathBuf, Arc<ProcMacroClient>)>> = Mutex::new(None);
impl Server {
    fn client(&self) -> Result<Arc<ProcMacroClient>, String> {
        let mut r = RUNNING.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((pid, path, c)) = &*r && *pid == std::process::id() && *path == self.path { return Ok(c.clone()); }
        let c = Arc::new(ProcMacroClient::spawn(&self.path, &self.env, self.version.as_ref(), 1).map_err(|e| e.to_string())?);
        // Détruire l'ancien client arrêterait un serveur dont l'autre processus se sert.
        std::mem::forget(r.replace((std::process::id(), self.path.clone(), c.clone())));
        Ok(c)
    }
    fn load(&self, dylib: &AbsPath) -> ProcMacroLoadResult {
        let c = self.client().map_err(|e| ProcMacroLoadingError::ProcMacroSrvError(e.into()))?;
        // Le client passe par rayon, dont les threads communs dureraient plus que cet appel.
        let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().map_err(|e| ProcMacroLoadingError::ProcMacroSrvError(e.to_string().into()))?;
        pool.install(|| load_cargo::load_proc_macro(&c, dylib, &[]))
    }
}

/// Une macro, retrouvée dans le serveur du processus courant.
struct Macro { server: Arc<Server>, dylib: AbsPathBuf, date: Option<SystemTime>, index: usize, loaded: Mutex<(u32, ProcMacro)> }
impl std::fmt::Debug for Macro { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "{}#{}", self.dylib, self.index) } }
impl ProcMacroExpander for Macro {
    fn expand(&self, db: &dyn SourceDatabase, subtree: &TopSubtree, attrs: Option<&TopSubtree>, env: &Env, def_site: Span, call_site: Span, mixed_site: Span, dir: String) -> Result<TopSubtree, ProcMacroExpansionError> {
        let m = {
            let mut l = self.loaded.lock().unwrap_or_else(|e| e.into_inner());
            if l.0 != std::process::id() {
                let all = self.server.load(&self.dylib).map_err(|e| ProcMacroExpansionError::System(e.to_string()))?;
                let new = all.into_iter().nth(self.index).ok_or_else(|| ProcMacroExpansionError::System("macro disparue".into()))?;
                std::mem::forget(std::mem::replace(&mut *l, (std::process::id(), new)));
            }
            l.1.expander.clone()
        };
        // Une macro qui lit des fichiers doit lire ceux du vrai worktree.
        let real = |p: &str| hir_expand::real(p.as_ref()).to_string_lossy().into_owned();
        let mut env = env.clone();
        for k in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] { if let Some(v) = env.get(k) { env.set(k, real(&v)); } }
        m.expand(db, subtree, attrs, &env, def_site, call_site, mixed_site, real(&dir))
    }
    fn eq_dyn(&self, other: &dyn ProcMacroExpander) -> bool {
        (other as &dyn std::any::Any).downcast_ref::<Self>().is_some_and(|o| (&self.dylib, self.date, self.index) == (&o.dylib, o.date, o.index))
    }
}

pub fn load(server: &Arc<Server>, dylib: &AbsPath) -> ProcMacroLoadResult {
    let date = std::fs::metadata(dylib).and_then(|m| m.modified()).ok();
    let wrap = |(index, m): (usize, ProcMacro)| ProcMacro {
        name: m.name.clone(), kind: m.kind, disabled: m.disabled,
        expander: Arc::new(Macro { server: server.clone(), dylib: dylib.to_path_buf(), date, index, loaded: Mutex::new((std::process::id(), m)) }),
    };
    Ok(server.load(dylib)?.into_iter().enumerate().map(wrap).collect())
}
