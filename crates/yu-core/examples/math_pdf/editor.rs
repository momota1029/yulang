//! Private line protocol between the workspace extension and the typesetter.
#[path = "../../native/allocator.rs"]
mod allocator;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{HashMap, HashSet},
    env, fs,
    io::{self, BufRead, Write},
    path::PathBuf,
    sync::Arc,
};
use yu_core::yumark::{Draft, Fonts, Item, Problem, Reveal, Session};

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "lowercase")]
enum Request {
    Build {
        revision: u64,
        changes: HashMap<PathBuf, Option<Arc<str>>>,
        english: bool,
        reveal: Option<Reveal>,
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
    Draft {
        revision: u64,
        text: String,
        page: usize,
    },
    Place {
        revision: u64,
        panel: usize,
        x: u32,
        y: u32,
    },
    Latex {
        revision: u64,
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
    let fonts = Fonts {
        math: font("latinmodern-math.otf")?,
        regular: font("HaranoAjiMincho-Regular.otf")?,
        bold: font("HaranoAjiGothic-Medium.otf")?,
    };
    let symbols = args.next().ok_or("missing math symbols")?;
    let mut session = Session::new(&name, fonts, &symbols).map_err(|e| e.to_string())?;
    let mut known = HashSet::new();
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        let request = serde_json::from_str(&line).map_err(|e| Problem::Message(e.to_string()));
        let mut bytes = Vec::new();
        let response = request
            .and_then(|req| answer(&mut session, req, &mut known, &mut bytes))
            .unwrap_or_else(|error| json!({"error":error}));
        // Only an explicit export has a binary payload after the JSON line.
        writeln!(out, "{response}")
            .and_then(|_| out.write_all(&bytes))
            .and_then(|_| out.flush())
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn answer(
    session: &mut Session,
    req: Request,
    known: &mut HashSet<u32>,
    bytes: &mut Vec<u8>,
) -> Result<Value, Problem> {
    match req {
        Request::Build {
            revision,
            changes,
            english,
            reveal,
        } => {
            let frame = session.build(revision, changes, english, reveal.as_ref())?;
            let info = serde_json::to_string(frame).map_err(|e| e.to_string())?;
            Ok(json!({"info":info,"features":["latex","reveal","draft","place"]}))
        }
        Request::View {
            revision,
            first,
            end,
            base,
            reset,
        } => {
            if reset {
                known.clear();
            }
            session.canvas(revision, first..end, base.filter(|_| !reset), known)
        }
        Request::Locate {
            revision,
            file,
            offset,
        } => Ok(json!({"hit":session.locate(revision, &file, offset)?})),
        Request::Draft {
            revision,
            text,
            page,
        } => {
            let draft = session.draft(revision, &text)?;
            draft_reply(session, &draft, page)
        }
        Request::Place {
            revision,
            panel,
            x,
            y,
        } => {
            let draft = session.place(revision, panel, x, y)?;
            let page = draft.frame().area.panels[panel].page;
            draft_reply(session, &draft, page)
        }
        Request::Latex { revision } => Ok(json!({"latex":session.latex(revision)?})),
        Request::Pdf { revision } => {
            *bytes = session.pdf(revision)?;
            Ok(json!({"bytes":bytes.len()}))
        }
    }
}

fn draft_reply(session: &Session, draft: &Draft, page: usize) -> Result<Value, Problem> {
    let index = page.min(draft.frame().count.saturating_sub(1));
    let sheet = draft.page(index)?;
    // Drafts never seed the canonical patch base or path dictionary.
    let mut sent = HashSet::new();
    let mut paths = vec![];
    for item in sheet.items {
        if let Item::Glyph(key, ..) = item
            && sent.insert(*key)
        {
            paths.push((*key, session.glyph(*key)?));
        }
    }
    Ok(
        json!({"info":serde_json::to_string(draft.frame()).map_err(|e| e.to_string())?,
                "view":draft.view(index)?, "patch":false, "paths":paths, "deferred":draft.deferred}),
    )
}
