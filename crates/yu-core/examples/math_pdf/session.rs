//! A request reads the source and fonts anew. Keep a checked image and
//! paragraph-local work. One line of JSON frames a reply even if
//! compilation, execution or typesetting fails.
use super::origins;
use std::{
    collections::BTreeSet,
    env,
    ffi::{OsStr, OsString},
    io::{self, BufRead, Write},
    path::Path,
    sync::Arc,
};
use yu_core::effect::nominal::syntax::{
    Diagnostic,
    script::{ManuscriptSession, Script},
};

pub(super) struct Editor {
    compiler: ManuscriptSession,
    reused: bool,
    pub lines: yu_core::typeset::pdf::mixed::LineCache,
}

pub(super) fn run(args: &[OsString]) -> Result<(), String> {
    let rest = &args[usize::from(args.first().is_some_and(|s| s == "--timings"))..];
    let rest = &rest[usize::from(rest.first().is_some_and(|s| s == "--map"))..];
    let file = match rest {
        [mode, file, _] if mode == "--html" && rest.len() == args.len() => file,
        [mode, file, _] | [mode, file, _, _, _, _, ..] if mode == "--flow" => file,
        _ => return Err("expected --session --html SOURCE OUTPUT or --session [--timings] [--map] --flow SOURCE OUTPUT [SYMBOLS MATH BODY]".into()),
    };
    let mut editor = Editor::new(Path::new(file));
    for request in io::stdin().lock().lines() {
        let request = request.map_err(|e| e.to_string())?;
        let result = if request == "build" {
            super::build(args, Some(&mut editor))
        } else {
            Err(String::from("expected build"))
        };
        if let Err(message) = result {
            reply(&serde_json::json!({"ok": false, "error": message}))?;
        }
    }
    Ok(())
}

/// The publisher supplies directories 0..count. Only this dedicated child
/// changes its working directory, never the publisher or the editor server.
/// Each frame reopens the manuscript and runs it with fresh runtime state.
pub(super) fn series(count: &OsStr, file: &OsStr, output: &OsStr) -> Result<(), String> {
    if Path::new(output).file_name() != Some(output) {
        return Err("expected an output file name inside each frame directory".into());
    }
    let count = count
        .to_str()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .ok_or("expected a positive frame count")?;
    let root = env::current_dir().map_err(|e| e.to_string())?;
    let file = Path::new(file).canonicalize().map_err(|e| e.to_string())?;
    let mut editor = Editor::new(&file);
    let args = ["--html".into(), file.into_os_string(), output.to_owned()];
    for i in 0..count {
        env::set_current_dir(root.join(i.to_string())).map_err(|e| format!("choice {i}: {e}"))?;
        super::build(&args, Some(&mut editor)).map_err(|e| format!("choice {i}: {e}"))?;
    }
    Ok(())
}

impl Editor {
    fn new(file: &Path) -> Self {
        Self {
            compiler: ManuscriptSession::new(file, "paper", "site"),
            reused: false,
            lines: Default::default(),
        }
    }

    pub fn compile(
        &mut self,
        text: Arc<str>,
        strings: &mut BTreeSet<String>,
    ) -> Result<(&Script, &mut yu_core::typeset::pdf::mixed::LineCache), Diagnostic> {
        let (script, reused) = self.compiler.compile(text, |s| {
            strings.insert(s.to_owned());
        })?;
        self.reused = reused;
        Ok((script, &mut self.lines))
    }

    pub fn done(&self, map: Option<origins::Map<'_>>) -> Result<(), String> {
        #[derive(serde::Serialize)]
        struct Built<'a> {
            ok: bool,
            reused: bool,
            reused_paragraphs: usize,
            map: Option<origins::Map<'a>>,
        }
        reply(&Built {
            ok: true,
            reused: self.reused,
            reused_paragraphs: self.lines.reused_paragraphs(),
            map,
        })
    }
}

fn reply(value: &impl serde::Serialize) -> Result<(), String> {
    let mut output = io::stdout().lock();
    serde_json::to_writer(&mut output, value).map_err(|e| e.to_string())?;
    output
        .write_all(b"\n")
        .and_then(|()| output.flush())
        .map_err(|e| e.to_string())
}
