//! Line editing and REPL commands belong to the native CLI. A pipe is a
//! stream of submissions only when the caller explicitly selects `repl`.
#[path = "repl/session.rs"]
mod session;

use rustyline::{Config, DefaultEditor, error::ReadlineError};
use session::{Reply, Session};
use std::{
    io::{self, IsTerminal, Write},
    process::ExitCode,
};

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
        let editor = DefaultEditor::with_config(config).map_err(|e| e.to_string())?;
        output("Yulang REPL  ·  :help for commands  ·  :quit to exit\n")?;
        Some(editor)
    } else {
        None
    };
    let mut session = Session::default();
    let mut pending: Option<Block> = None;
    let mut status = ExitCode::SUCCESS;
    loop {
        let line = if let Some(editor) = &mut editor {
            let prompt = if pending.is_some() { "... " } else { "yu> " };
            match editor.readline(prompt) {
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
        // End of input closes an automatic continuation, just like a blank
        // line. An explicit block must have its matching terminator.
        let eof = line.is_none();
        let line = line.unwrap_or_default();
        let input = line.trim();
        let quit = eof || matches!(input, ":quit" | ":q");
        let result = if let Some(mut block) = pending.take() {
            match input {
                ":cancel" => continue,
                _ if eof && block.explicit => return Err("unfinished block: expected :}".into()),
                _ if quit && block.explicit => break,
                ":}" => (),
                _ if quit || (!block.explicit && input.is_empty()) => (),
                _ => {
                    block.text.push_str(&line);
                    block.text.push('\n');
                    pending = Some(block);
                    continue;
                }
            }
            if block.text.trim().is_empty() {
                continue;
            }
            session.submit(&block.text, depth, true)
        } else {
            match input {
                _ if quit => break,
                "" => continue,
                ":help" | ":?" => Ok(Reply::Done(HELP.into())),
                ":reset" => {
                    session = Session::default();
                    continue;
                }
                ":{" => {
                    pending = Some(Block {
                        text: String::new(),
                        explicit: true,
                    });
                    continue;
                }
                ":type" | ":t" => Err("usage: :type EXPR".into()),
                _ if let Some((":type" | ":t", expr)) = input.split_once(char::is_whitespace) => {
                    session.type_of(expr.trim_start()).map(Reply::Done)
                }
                _ => session.submit(input, depth, false),
            }
        };
        match result {
            Ok(Reply::More) => {
                pending = Some(Block {
                    text: format!("{input}\n"),
                    explicit: false,
                });
            }
            Ok(Reply::Done(text)) => {
                output(&text)?;
                if interactive && !text.is_empty() && !text.ends_with('\n') {
                    output("\n")?;
                }
            }
            Err(message) => {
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

struct Block {
    text: String,
    explicit: bool,
}

fn output(text: &str) -> Result<(), String> {
    let mut out = io::stdout().lock();
    out.write_all(text.as_bytes())
        .and_then(|()| out.flush())
        .map_err(|e| format!("stdout: {e}"))
}

const USAGE: &str = "usage: yulang repl [--depth N]";
const HELP: &str = "\
Enter a definition or expression. Try `my twice x = x + x`, then `twice 21`.
A blank line submits an incomplete entry at the ... prompt.

  :type EXPR   Show the inferred type without running EXPR (also :t)
  :{ and :}    Begin and submit a block, each on its own line
  :cancel      Discard the pending block
  :reset       Clear the session
  :help        Show this help
  :quit        Exit (also :q or Ctrl-D)

Each entry reruns the accepted script with the Playground host.
Only new results are printed. Native file, network and clock access is unavailable.
";
