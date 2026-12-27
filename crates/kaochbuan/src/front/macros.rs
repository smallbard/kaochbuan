//! Procedural macros, through rust-analyzer's server. Each process has its own: after a `fork`, the inherited pipe
//! would be used by several processes at once. They are started again only if a macro has to be expanded.
use std::{
    collections::HashMap,
    sync::{Arc, Mutex},
    thread::ThreadId,
    time::{Duration, Instant, SystemTime},
};

use base_db::{Env, ProcMacroLoadingError, SourceDatabase};
use hir_expand::{
    proc_macro::{ProcMacro, ProcMacroExpander, ProcMacroExpansionError, ProcMacroLoadResult},
    tt::TopSubtree,
};
use proc_macro_api::client::ProcMacroClient;
use span::Span;
use vfs::{AbsPath, AbsPathBuf};

/// What is needed to start the server.
#[derive(Debug)]
pub struct Server {
    pub path: AbsPathBuf,
    pub env: rustc_hash::FxHashMap<String, Option<String>>,
    pub version: Option<semver::Version>,
}
/// A running server, and who used it last.
struct Running {
    client: Arc<ProcMacroClient>,
    user: ThreadId,
    last: Instant,
}
/// Servers of this process. A crate always keeps the same one: as with rustc, a macro can remember its previous
/// calls there.
struct Pool {
    pid: u32,
    path: AbsPathBuf,
    all: Vec<Running>,
    place: HashMap<String, usize>,
}
static POOL: Mutex<Option<Pool>> = Mutex::new(None);
impl Server {
    /// Server of this crate, and its number. A server answers only one request at a time: one is needed per thread
    /// that resolves names, but no more.
    fn client(&self, krate: &str) -> Result<(usize, Arc<ProcMacroClient>), String> {
        let mut p = POOL.lock().unwrap_or_else(|e| e.into_inner());
        if p.as_ref().is_none_or(|p| p.pid != std::process::id() || p.path != self.path) {
            // Dropping the old clients would stop servers that the other process is using.
            std::mem::forget(p.replace(Pool {
                pid: std::process::id(),
                path: self.path.clone(),
                all: vec![],
                place: HashMap::new(),
            }));
        }
        let p = p.as_mut().expect("set above");
        let (me, now) = (std::thread::current().id(), Instant::now());
        let known = p.place.get(krate).copied().or_else(|| p.all.iter().position(|r| r.user == me));
        let oldest = || {
            p.all
                .iter()
                .enumerate()
                .min_by_key(|r| r.1.last)
                .filter(|r| p.all.len() >= crate::front::names::threads() || now - r.1.last > Duration::from_secs(1))
                .map(|r| r.0)
        };
        let i = match known.or_else(oldest) {
            Some(i) => i,
            None => {
                let c = ProcMacroClient::spawn(&self.path, &self.env, self.version.as_ref(), 1)
                    .map_err(|e| e.to_string())?;
                p.all.push(Running { client: Arc::new(c), user: me, last: now });
                p.all.len() - 1
            }
        };
        if !p.place.contains_key(krate) {
            p.place.insert(krate.to_owned(), i);
        }
        (p.all[i].user, p.all[i].last) = (me, now);
        Ok((i, p.all[i].client.clone()))
    }
}
fn load_in(c: &ProcMacroClient, dylib: &AbsPath) -> ProcMacroLoadResult {
    // The client goes through rayon, whose shared threads would last longer than this call.
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .map_err(|e| ProcMacroLoadingError::ProcMacroSrvError(e.to_string().into()))?;
    pool.install(|| load_cargo::load_proc_macro(c, dylib, &[]))
}

/// A macro, found again in the server of the current process.
struct Macro {
    server: Arc<Server>,
    dylib: AbsPathBuf,
    date: Option<SystemTime>,
    index: usize,
    /// Process, and the macro in each of its servers.
    loaded: Mutex<(u32, HashMap<usize, ProcMacro>)>,
}
impl std::fmt::Debug for Macro {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}#{}", self.dylib, self.index)
    }
}
impl ProcMacroExpander for Macro {
    fn expand(
        &self,
        db: &dyn SourceDatabase,
        subtree: &TopSubtree,
        attrs: Option<&TopSubtree>,
        env: &Env,
        def_site: Span,
        call_site: Span,
        mixed_site: Span,
        dir: String,
    ) -> Result<TopSubtree, ProcMacroExpansionError> {
        let krate = ["CARGO_MANIFEST_DIR", "CARGO_CRATE_NAME"].map(|k| env.get(k).unwrap_or_default()).join(" ");
        let (n, client) = self.server.client(&krate).map_err(ProcMacroExpansionError::System)?;
        let known = {
            let mut l = self.loaded.lock().unwrap_or_else(|e| e.into_inner());
            if l.0 != std::process::id() {
                std::mem::forget(std::mem::replace(&mut *l, (std::process::id(), HashMap::new())));
            }
            l.1.get(&n).map(|m| m.expander.clone())
        };
        let m = match known {
            Some(m) => m,
            None => {
                let all = load_in(&client, &self.dylib).map_err(|e| ProcMacroExpansionError::System(e.to_string()))?;
                let new = all
                    .into_iter()
                    .nth(self.index)
                    .ok_or_else(|| ProcMacroExpansionError::System("macro is gone".into()))?;
                self.loaded.lock().unwrap_or_else(|e| e.into_inner()).1.entry(n).or_insert(new).expander.clone()
            }
        };
        // A macro that reads files must read those of the real worktree.
        let real = |p: &str| hir_expand::real(p.as_ref()).to_string_lossy().into_owned();
        let mut env = env.clone();
        for k in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH", "OUT_DIR"] {
            if let Some(v) = env.get(k) {
                env.set(k, real(&v));
            }
        }
        m.expand(db, subtree, attrs, &env, def_site, call_site, mixed_site, real(&dir))
    }
    fn eq_dyn(&self, other: &dyn ProcMacroExpander) -> bool {
        (other as &dyn std::any::Any)
            .downcast_ref::<Self>()
            .is_some_and(|o| (&self.dylib, self.date, self.index) == (&o.dylib, o.date, o.index))
    }
}

pub fn load(server: &Arc<Server>, dylib: &AbsPath) -> ProcMacroLoadResult {
    let date = std::fs::metadata(dylib).and_then(|m| m.modified()).ok();
    let wrap = |n: usize, (index, m): (usize, ProcMacro)| ProcMacro {
        name: m.name.clone(),
        kind: m.kind,
        disabled: m.disabled,
        expander: Arc::new(Macro {
            server: server.clone(),
            dylib: dylib.to_path_buf(),
            date,
            index,
            loaded: Mutex::new((std::process::id(), HashMap::from([(n, m)]))),
        }),
    };
    let (n, client) = server.client("").map_err(|e| ProcMacroLoadingError::ProcMacroSrvError(e.into()))?;
    let wrap = |m| wrap(n, m);
    Ok(load_in(&client, dylib)?.into_iter().enumerate().map(wrap).collect())
}
