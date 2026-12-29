//! A request reads the source and fonts anew. Keep a checked image and
//! paragraph-local work. One line of JSON frames a reply even if
//! compilation, execution or typesetting fails.
use super::{Data, Font, Table, fonts, measure, origins};
use std::{
    collections::BTreeSet,
    env,
    ffi::{OsStr, OsString},
    io::{self, BufRead, Write},
    path::Path,
    rc::Rc,
    sync::Arc,
};
use yu_core::effect::nominal::syntax::{
    Diagnostic,
    script::{ManuscriptSession, Script},
};

pub(super) struct Editor {
    math: Option<Rc<Math>>,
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

// One measured --flow face. The font and its key share the same bytes.
// A successfully installed companion already owns its exact input in Table.
pub(super) struct Math {
    primary: Data,
    symbols: String,
    pub font: Font,
    pub table: Table,
}

impl Editor {
    fn new(file: &Path) -> Self {
        Self {
            math: None,
            compiler: ManuscriptSession::new(file, "paper", "site"),
            reused: false,
            lines: Default::default(),
        }
    }

    pub(super) fn math(
        &mut self,
        path: &OsStr,
        primary: Data,
        symbols: &str,
    ) -> Result<Rc<Math>, String> {
        let read_script = || fonts::script(Path::new(path).parent());
        let mut checked = None;
        if let Some(old) = &self.math
            && old.symbols == symbols
            && old.primary.as_ref() == primary.as_ref()
        {
            let script = read_script();
            if old.table.script.as_ref().map(|face| face.data.as_ref()) == script.as_deref() {
                return Ok(old.clone());
            }
            checked = Some(script);
        }
        // Preserve primary error precedence. Read the optional companion only
        // after verifying this primary, and never reopen it after a mismatch.
        let mut table = measure::table(primary.as_ref(), symbols, true)
            .map_err(|e| format!("{path:?}: {e}"))?;
        let installed = checked
            .unwrap_or_else(read_script)
            .is_none_or(|bytes| table.install_script(bytes));
        let font = Font::new(primary.clone(), 0).ok_or("invalid font")?;
        const MAX_FACE: usize = 8 << 20;
        let small = primary.as_ref().len() <= MAX_FACE
            && symbols.len() <= 16 << 10
            && table
                .script
                .as_ref()
                .is_none_or(|s| s.data.as_ref().len() <= MAX_FACE)
            && table.values().nth(131_072).is_none();
        let current = Rc::new(Math {
            primary,
            symbols: symbols.into(),
            font,
            table,
        });
        // An ignored invalid companion has no retained bytes to compare.
        self.math = (installed && small).then(|| current.clone());
        Ok(current)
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

#[test]
#[ignore = "requires LM_MATH and STIX_MATH"]
fn measured_face_tracks_primary_companion_and_symbols() {
    use std::fs;

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join(fonts::MATH);
    let script = dir.path().join(fonts::SCRIPT);
    let mut editor = Editor::new(Path::new("main.yu"));
    let mut read =
        |symbols: &str| editor.math(path.as_os_str(), fs::read(&path).unwrap().into(), symbols);
    let mut primary = fs::read(std::env::var_os("LM_MATH").unwrap()).unwrap();
    fs::write(&path, &primary).unwrap();
    let first = read("𝑥").unwrap();
    assert!(Rc::ptr_eq(&first, &read("𝑥").unwrap()));
    assert!(!Rc::ptr_eq(&first, &read("𝑥+").unwrap()));

    let mut companion = fs::read(std::env::var_os("STIX_MATH").unwrap()).unwrap();
    fs::write(&script, &companion).unwrap();
    let both = read("𝑥+").unwrap();
    assert!(both.table.script.is_some());
    assert!(Rc::ptr_eq(&both, &read("𝑥+").unwrap()));
    companion.fill(0);
    fs::write(&script, &companion).unwrap();
    assert!(read("𝑥+").unwrap().table.script.is_none());
    fs::write(&script, both.table.script.as_ref().unwrap().data.as_ref()).unwrap();
    assert!(read("𝑥+").unwrap().table.script.is_some());
    fs::remove_file(&script).unwrap();
    assert!(read("𝑥+").unwrap().table.script.is_none());

    primary.fill(0);
    fs::write(&path, primary).unwrap();
    assert!(read("𝑥+").is_err());
}
