//! Line editing and REPL commands belong to the native CLI. A pipe is a
//! stream of submissions only when the caller explicitly selects `repl`.

use rustyline::{
    Config, Editor, Helper,
    completion::Completer,
    error::ReadlineError,
    highlight::{CmdKind, Highlighter},
    hint::Hinter,
    history::DefaultHistory,
    validate::Validator,
};
use std::{
    borrow::Cow,
    io::{self, IsTerminal, Write},
    process::ExitCode,
};
use yu_core::effect::nominal::syntax::Prelude;
use yu_core::repl::{Error, Reply, Session, continuation_indent};

pub(super) fn command(args: &[String]) -> Result<ExitCode, String> {
    let depth = match args {
        [] => 131_072,
        [flag] if matches!(flag.as_str(), "--help" | "-h") => {
            return output(&format!("{USAGE}\n\n{HELP}")).map(|()| ExitCode::SUCCESS);
        }
        [flag, depth] if flag == "--depth" => depth.parse().map_err(|_| USAGE)?,
        _ => return Err(USAGE.into()),
    };
    let interactive = io::stdin().is_terminal() && io::stdout().is_terminal();
    let mut editor = if interactive {
        let config = Config::builder().auto_add_history(true).build();
        let mut editor = Editor::<InputColors, DefaultHistory>::with_config(config)
            .map_err(|e| e.to_string())?;
        if std::env::var_os("NO_COLOR").is_none() {
            editor.set_helper(Some(InputColors));
        }
        output("Yuami REPL  ·  :help for commands  ·  :quit to exit\n")?;
        Some(editor)
    } else {
        None
    };
    let mut session = Session::default();
    let mut pending: Option<String> = None;
    let mut status = ExitCode::SUCCESS;
    loop {
        let line = if let Some(editor) = &mut editor {
            let prompt = if pending.is_some() { "... " } else { "yu> " };
            let indent = pending
                .as_deref()
                .map(continuation_indent)
                .unwrap_or_default();
            match editor.readline_with_initial(prompt, (&indent, "")) {
                Ok(line) => Some(line),
                Err(ReadlineError::Interrupted) => {
                    pending = None;
                    continue;
                }
                Err(ReadlineError::Eof) => None,
                Err(e) => return Err(e.to_string()),
            }
        } else {
            io::stdin()
                .lines()
                .next()
                .transpose()
                .map_err(|e| format!("stdin: {e}"))?
        };
        // At EOF, let the compiler diagnose incomplete source. An explicit
        // REPL block must have its own terminator.
        let eof = line.is_none();
        let line = line.unwrap_or_default();
        let input = line.trim();
        let quit = eof || matches!(input, ":quit" | ":q");
        let text = if let Some(mut block) = pending.take() {
            if input == ":cancel" {
                continue;
            }
            if quit && block.lines().next() == Some(":{") {
                if eof {
                    return Err("unfinished block: expected :}".into());
                }
                break;
            }
            if !quit {
                block.push('\n');
                block.push_str(&line);
            }
            block
        } else {
            match input {
                _ if quit => break,
                "" => continue,
                ":help" | ":?" => {
                    output(HELP)?;
                    continue;
                }
                ":reset" => {
                    session = Session::default();
                    continue;
                }
                _ => input.to_owned(),
            }
        };
        let result = if quit {
            session.finish(&text, depth)
        } else {
            session.submit(&text, depth)
        };
        match result {
            Ok(Reply::More) => pending = Some(text),
            Ok(Reply::Done { text, warnings }) => {
                if !warnings.is_empty() {
                    eprint!("{warnings}");
                }
                output(&text)?;
                if interactive && !text.is_empty() && !text.ends_with('\n') {
                    output("\n")?;
                }
            }
            Err(error) => {
                let message = match error {
                    Error::Runtime(e) => crate::runtime_error(e),
                    Error::Message(message) => message,
                };
                eprintln!("{message}");
                if !interactive {
                    status = ExitCode::FAILURE;
                }
            }
        }
        if quit {
            break;
        }
    }
    Ok(status)
}

struct InputColors;

impl Helper for InputColors {}
impl Validator for InputColors {}
impl Hinter for InputColors {
    type Hint = String;
}
impl Completer for InputColors {
    type Candidate = String;
}

impl Highlighter for InputColors {
    fn highlight_char(&self, _: &str, _: usize, kind: CmdKind) -> bool {
        kind != CmdKind::MoveCursor
    }

    fn highlight<'l>(&self, line: &'l str, _: usize) -> Cow<'l, str> {
        if line.trim_start().starts_with(':') {
            return Cow::Borrowed(line);
        }
        let Ok(lib) = Prelude::standard() else {
            return Cow::Borrowed(line);
        };
        let mut painted = String::new();
        let mut cursor = 0;
        for t in lib.editor_fragment(line).flat_map(|t| t.paint()) {
            let color = match t.kind {
                "sigil" => "96",
                "keyword" | "operator" => "95",
                "function" | "method" => "32",
                "type" | "enum" | "enumMember" | "regexp" => "36",
                "typeParameter" => "35",
                "parameter" | "label" => "33",
                "property" | "number" => "94",
                "event" | "escape" => "91",
                "string" => "92",
                "comment" | "namespace" => "90",
                _ => continue,
            };
            painted.push_str(&line[cursor..t.range.start]);
            painted.push_str("\x1b[");
            painted.push_str(color);
            painted.push('m');
            painted.push_str(&line[t.range.clone()]);
            painted.push_str("\x1b[0m");
            cursor = t.range.end;
        }
        if cursor == 0 {
            return Cow::Borrowed(line);
        }
        painted.push_str(&line[cursor..]);
        Cow::Owned(painted)
    }
}

fn output(text: &str) -> Result<(), String> {
    let mut out = io::stdout().lock();
    out.write_all(text.as_bytes())
        .and_then(|()| out.flush())
        .map_err(|e| format!("stdout: {e}"))
}

const USAGE: &str = "usage: yuami repl [--depth N]";
const HELP: &str = "\
Enter a definition or expression. Try `my twice x = x + x`, then `twice 21`.
Start with { and enter the matching } to run a block with local definitions.
After = or : press Enter to indent. Finish the block with a blank line.

  :type EXPR   Show the inferred type without running EXPR (also :t)
  :{ and :}    Group entries in the session scope, each command on its own line
  :cancel      Discard the pending block
  :reset       Clear the session
  :help        Show this help
  :quit        Exit (also :q or Ctrl-D)

Each entry reruns the accepted script with the Playground host.
Only new results are printed. Native file, network and clock access is unavailable.
";
