use crate::catalan::decode_raw;
use crate::parser::{parse_expr, parse_program, Expr, FromItems, ImportSpec, Stmt};
use crate::term::RawTerm;
use crate::vm::{RunConfig, Vm};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

const BUNDLED_STD: &[(&str, &str)] = &[
    ("std/tags", include_str!("../std/tags.ltc")),
    ("std/pair", include_str!("../std/pair.ltc")),
    ("std/combinators", include_str!("../std/combinators.ltc")),
    ("std/bool", include_str!("../std/bool.ltc")),
    ("std/nat", include_str!("../std/nat.ltc")),
    ("std/list", include_str!("../std/list.ltc")),
    ("std/prelude", include_str!("../std/prelude.ltc")),
];

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ModuleKey {
    File(PathBuf),
    Bundled(String),
}

impl ModuleKey {
    fn display(&self) -> String {
        match self {
            ModuleKey::File(p) => p.display().to_string(),
            ModuleKey::Bundled(name) => format!("<bundled:{}>", name),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct LoadedModule {
    pub defs: HashMap<String, RawTerm>,
    pub def_order: Vec<String>,
    pub modules: HashMap<String, HashMap<String, RawTerm>>,
    pub evals: Vec<RawTerm>,
}

/// Pure module & import loader: resolves `Δ`, references, and applications directly to `RawTerm`s.
pub struct Loader {
    search_paths: Vec<PathBuf>,
    cache: HashMap<ModuleKey, LoadedModule>,
    loading: Vec<ModuleKey>,
    vm: Vm,
}

impl Default for Loader {
    fn default() -> Self {
        Self::new()
    }
}

impl Loader {
    pub fn new() -> Self {
        Self {
            search_paths: Vec::new(),
            cache: HashMap::new(),
            loading: Vec::new(),
            vm: Vm::new(),
        }
    }

    pub fn add_search_path(&mut self, path: impl Into<PathBuf>) {
        self.search_paths.push(path.into());
    }

    pub fn load_file(&mut self, path: impl AsRef<Path>) -> Result<LoadedModule, String> {
        let canonical = fs::canonicalize(path.as_ref())
            .map_err(|e| format!("cannot open `{}`: {}", path.as_ref().display(), e))?;
        self.load_by_key(ModuleKey::File(canonical))
    }

    pub fn load_module(
        &mut self,
        spec: &str,
        base_dir: Option<&Path>,
    ) -> Result<LoadedModule, String> {
        let key = self.resolve_module_key(spec, base_dir)?;
        self.load_by_key(key)
    }

    pub fn compile_source(
        &mut self,
        src: &str,
        base_dir: Option<&Path>,
    ) -> Result<LoadedModule, String> {
        let mut env = LoadedModule::default();
        self.exec_source_into(src, base_dir, &mut env)?;
        Ok(env)
    }

    pub fn exec_source_into(
        &mut self,
        src: &str,
        base_dir: Option<&Path>,
        env: &mut LoadedModule,
    ) -> Result<(), String> {
        let prog = parse_program(src)?;
        for stmt in prog.stmts {
            self.exec_stmt(stmt, base_dir, env)?;
        }
        Ok(())
    }

    pub fn compile_expr_str(
        &mut self,
        expr_src: &str,
        env: &LoadedModule,
    ) -> Result<RawTerm, String> {
        let expr = parse_expr(expr_src)?;
        Self::lower_expr(&expr, env)
    }

    pub fn lower_expr(expr: &Expr, env: &LoadedModule) -> Result<RawTerm, String> {
        match expr {
            Expr::Delta => Ok(RawTerm::Delta),
            Expr::Ref(name) => env
                .defs
                .get(name)
                .cloned()
                .ok_or_else(|| format!("undefined identifier `{}`", name)),
            Expr::Qualified(mod_name, member) => env
                .modules
                .get(mod_name)
                .ok_or_else(|| format!("unknown imported module `{}`", mod_name))?
                .get(member)
                .cloned()
                .ok_or_else(|| {
                    format!("symbol `{}` not found in module `{}`", member, mod_name)
                }),
            Expr::App(l, r) => Ok(RawTerm::app(
                Self::lower_expr(l, env)?,
                Self::lower_expr(r, env)?,
            )),
        }
    }

    fn resolve_module_key(
        &self,
        spec: &str,
        base_dir: Option<&Path>,
    ) -> Result<ModuleKey, String> {
        let norm_spec = spec.trim_end_matches(".ltc");
        let with_ext = if spec.ends_with(".ltc") {
            spec.to_string()
        } else {
            format!("{}.ltc", spec)
        };

        if let Some(dir) = base_dir {
            let candidate = dir.join(&with_ext);
            if candidate.is_file() {
                let canon = fs::canonicalize(&candidate)
                    .map_err(|e| format!("cannot canonicalize `{}`: {}", candidate.display(), e))?;
                return Ok(ModuleKey::File(canon));
            }
        }

        for sp in &self.search_paths {
            let candidate = sp.join(&with_ext);
            if candidate.is_file() {
                let canon = fs::canonicalize(&candidate)
                    .map_err(|e| format!("cannot canonicalize `{}`: {}", candidate.display(), e))?;
                return Ok(ModuleKey::File(canon));
            }
        }

        let direct = PathBuf::from(&with_ext);
        if direct.is_file() {
            let canon = fs::canonicalize(&direct)
                .map_err(|e| format!("cannot canonicalize `{}`: {}", direct.display(), e))?;
            return Ok(ModuleKey::File(canon));
        }

        if BUNDLED_STD.iter().any(|(k, _)| *k == norm_spec) {
            return Ok(ModuleKey::Bundled(norm_spec.to_string()));
        }

        Err(format!("cannot resolve module `{}`", spec))
    }

    fn load_by_key(&mut self, key: ModuleKey) -> Result<LoadedModule, String> {
        if let Some(cached) = self.cache.get(&key) {
            return Ok(cached.clone());
        }
        if self.loading.contains(&key) {
            let chain: Vec<_> = self
                .loading
                .iter()
                .map(|k| k.display())
                .chain(std::iter::once(key.display()))
                .collect();
            return Err(format!("circular import detected: {}", chain.join(" -> ")));
        }

        self.loading.push(key.clone());
        let res = (|| -> Result<LoadedModule, String> {
            let (src, base_dir): (String, Option<PathBuf>) = match &key {
                ModuleKey::File(p) => {
                    let text = fs::read_to_string(p)
                        .map_err(|e| format!("failed to read `{}`: {}", p.display(), e))?;
                    (text, p.parent().map(|d| d.to_path_buf()))
                }
                ModuleKey::Bundled(name) => {
                    let text = BUNDLED_STD
                        .iter()
                        .find(|(k, _)| *k == name.as_str())
                        .map(|(_, s)| (*s).to_string())
                        .ok_or_else(|| format!("unknown bundled module `{}`", name))?;
                    (text, None)
                }
            };
            let mut env = LoadedModule::default();
            self.exec_source_into(&src, base_dir.as_deref(), &mut env)?;
            Ok(env)
        })();
        self.loading.pop();

        let module = res?;
        self.cache.insert(key, module.clone());
        Ok(module)
    }

    fn exec_stmt(
        &mut self,
        stmt: Stmt,
        base_dir: Option<&Path>,
        env: &mut LoadedModule,
    ) -> Result<(), String> {
        match stmt {
            Stmt::Import(spec, span) => match spec {
                ImportSpec::Module { path, alias } => {
                    let loaded = self
                        .load_module(&path, base_dir)
                        .map_err(|e| format!("at {}: {}", span, e))?;
                    let mod_name = alias.unwrap_or_else(|| default_module_name(&path));
                    env.modules.insert(mod_name, loaded.defs);
                }
                ImportSpec::From { path, items } => {
                    let loaded = self
                        .load_module(&path, base_dir)
                        .map_err(|e| format!("at {}: {}", span, e))?;
                    match items {
                        FromItems::All => {
                            for name in &loaded.def_order {
                                if let Some(term) = loaded.defs.get(name) {
                                    insert_def(env, name.clone(), term.clone());
                                }
                            }
                        }
                        FromItems::Named(list) => {
                            for (orig, alias) in list {
                                let term = loaded.defs.get(&orig).ok_or_else(|| {
                                    format!(
                                        "at {}: symbol `{}` not found in module `{}`",
                                        span, orig, path
                                    )
                                })?;
                                let target = alias.unwrap_or(orig);
                                insert_def(env, target, term.clone());
                            }
                        }
                    }
                }
                ImportSpec::Binary { path, name } => {
                    let file_path = resolve_binary_path(&path, base_dir);
                    let bytes = fs::read(&file_path).map_err(|e| {
                        format!(
                            "at {}: failed to read binary `{}`: {}",
                            span,
                            file_path.display(),
                            e
                        )
                    })?;
                    let tree = decode_raw(&bytes);
                    insert_def(env, name, tree);
                }
            },
            Stmt::Def {
                name,
                body,
                normalize,
                span,
            } => {
                let mut raw = Self::lower_expr(&body, env)
                    .map_err(|e| format!("at {} in `def {}`: {}", span, name, e))?;
                if normalize {
                    let (norm_term, _) = self
                        .vm
                        .eval(&raw, &RunConfig::default())
                        .map_err(|e| format!("at {} in `norm def {}`: {}", span, name, e))?;
                    raw = norm_term;
                }
                insert_def(env, name, raw);
            }
            Stmt::Eval(expr, span) => {
                let raw = Self::lower_expr(&expr, env)
                    .map_err(|e| format!("at {} in `eval`: {}", span, e))?;
                env.evals.push(raw);
            }
        }
        Ok(())
    }
}

fn insert_def(env: &mut LoadedModule, name: String, term: RawTerm) {
    if !env.defs.contains_key(&name) {
        env.def_order.push(name.clone());
    }
    env.defs.insert(name, term);
}

fn default_module_name(spec: &str) -> String {
    let trimmed = spec.trim_end_matches(".ltc");
    Path::new(trimmed)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(trimmed)
        .to_string()
}

fn resolve_binary_path(path: &str, base_dir: Option<&Path>) -> PathBuf {
    let p = Path::new(path);
    if p.is_absolute() {
        return p.to_path_buf();
    }
    if let Some(dir) = base_dir {
        let joined = dir.join(p);
        if joined.exists() {
            return joined;
        }
    }
    p.to_path_buf()
}
