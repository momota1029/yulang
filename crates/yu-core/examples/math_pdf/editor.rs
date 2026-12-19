//! Private line protocol between the workspace extension and the typesetter.
#[path = "../../native/allocator.rs"]
mod allocator;
mod bibliography;
mod canvas;
mod measure;
mod origins;
mod outline;
mod painter;
mod panels;
mod print;
mod proof;
#[allow(dead_code)]
mod scene;
mod texts;

fn now() -> f64 {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    START
        .get_or_init(std::time::Instant::now)
        .elapsed()
        .as_secs_f64()
        * 1000.
}
use proof::{Preview, Problem, Proof};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{HashMap, HashSet},
    env, fs,
    io::{self, BufRead, Write},
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_core::effect::nominal::syntax::script::ManuscriptSession;

// One connection per preview. The editor owns all file reads, revision
// numbers and output paths. Even a failed edit becomes the next input base.
struct Session {
    preview: Preview,
    files: HashMap<PathBuf, Arc<str>>,
    current: Option<(u64, Proof)>,
    exportable: bool,
    previous: Option<(u64, Proof)>,
    known: HashSet<u32>,
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "lowercase")]
enum Request {
    Build {
        revision: u64,
        changes: HashMap<PathBuf, Option<Arc<str>>>,
        english: bool,
    },
    View {
        revision: u64,
        first: usize,
        end: usize,
        base: Option<u64>,
        #[serde(default)]
        reset: bool,
    },
    Locate {
        revision: u64,
        file: PathBuf,
        offset: usize,
    },
    Pdf {
        revision: u64,
    },
}

fn main() -> Result<(), String> {
    std::thread::Builder::new()
        .name("yumark-canvas".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(serve)
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "typesetter aborted".to_string())?
}

fn serve() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let name = args.next().ok_or("missing entry file")?;
    let dir = PathBuf::from(args.next().ok_or("missing font directory")?);
    let font = |name: &str| fs::read(dir.join(name)).map_err(|e| format!("{name}: {e}"));
    let compiler = ManuscriptSession::new(Path::new(&name), "paper", "site");
    let preview = Preview::open(
        &name,
        compiler,
        &args.next().ok_or("missing math symbols")?,
        font("latinmodern-math.otf")?,
        font("HaranoAjiMincho-Regular.otf")?,
        font("HaranoAjiGothic-Medium.otf")?,
    )?;
    let mut session = Session {
        preview,
        files: HashMap::new(),
        current: None,
        exportable: false,
        previous: None,
        known: HashSet::new(),
    };
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        let request = serde_json::from_str(&line).map_err(|e| Problem::Message(e.to_string()));
        let mut bytes = Vec::new();
        let response = request
            .and_then(|req| session.answer(req, &mut bytes))
            .unwrap_or_else(|error| json!({"error":error}));
        // Only an explicit export has a binary payload after the JSON line.
        writeln!(out, "{response}")
            .and_then(|_| out.write_all(&bytes))
            .and_then(|_| out.flush())
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

impl Session {
    fn answer(&mut self, req: Request, bytes: &mut Vec<u8>) -> Result<Value, Problem> {
        let current = |revision| {
            self.current
                .as_ref()
                .filter(|(n, _)| *n == revision)
                .map(|(_, p)| p)
                .ok_or_else(|| Problem::Message("outdated preview".into()))
        };
        match req {
            Request::Build {
                revision,
                changes,
                english,
            } => {
                self.exportable = false;
                for (path, value) in changes {
                    if let Some(source) = value {
                        self.files.insert(path, source);
                    } else {
                        self.files.remove(&path);
                    }
                }
                let proof = self.preview.compose(&self.files, english)?;
                let info = proof.info()?;
                self.previous = self.current.replace((revision, proof));
                self.exportable = true;
                Ok(json!({"info":info}))
            }
            Request::View {
                revision,
                first,
                end,
                base,
                reset,
            } => {
                let proof = current(revision)?;
                if first > end || end > proof.count() {
                    return Err(Problem::Message("invalid page range".into()));
                }
                let old = self
                    .previous
                    .as_ref()
                    .filter(|(n, p)| Some(*n) == base && end <= p.count() && !reset);
                let view = if let Some((_, previous)) = old {
                    proof.patch(previous, first, end)?
                } else {
                    proof.view(first, end)?
                };
                if reset {
                    self.known.clear();
                }
                let mut paths = Vec::new();
                for key in proof.glyphs(first, end) {
                    if self.known.insert(key) {
                        paths.push((key, self.preview.glyph(key)?));
                    }
                }
                let selection = proof.selection(old.map(|(_, p)| p), first, end);
                Ok(json!({
                    "view": view, "links": proof.links(first, end), "selection": selection,
                    "paths": paths, "patch": old.is_some(),
                }))
            }
            Request::Locate {
                revision,
                file,
                offset,
            } => Ok(json!({"hit":current(revision)?.locate(&file,offset)})),
            Request::Pdf { revision } => {
                if !self.exportable {
                    return Err(Problem::Message("outdated preview".into()));
                }
                *bytes = current(revision)?.pdf()?;
                Ok(json!({"bytes":bytes.len()}))
            }
        }
    }
}
