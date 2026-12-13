//! Execute a checked Yulang source file with the standard prelude.
use std::{env, fs, io, process::ExitCode};
use yu_core::effect::nominal::syntax::{Prelude, script::RunError};

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let mode = args.next();
    let usage =
        "usage: yulang run [--print-roots] [--depth N] FILE | yulang check FILE | yulang test FILE";
    let mut args = args.peekable();
    let mut print = false;
    let mut depth = None;
    match mode.as_deref() {
        Some("run") => loop {
            match args.peek().map(String::as_str) {
                Some("--print-roots") if !print => {
                    args.next();
                    print = true;
                }
                Some("--depth") if depth.is_none() => {
                    args.next();
                    depth = Some(
                        args.next()
                            .ok_or(usage)?
                            .parse::<usize>()
                            .map_err(|_| usage)?,
                    );
                }
                Some(flag) if flag.starts_with("--") => return Err(usage.into()),
                _ => break,
            }
        },
        Some("check" | "test") => (),
        _ => return Err(usage.into()),
    }
    let path = args.next().ok_or(usage)?;
    if args.next().is_some() {
        return Err(usage.into());
    }
    let text = if path == "-" {
        io::read_to_string(io::stdin().lock())
    } else {
        fs::read_to_string(&path)
    }
    .map_err(|e| format!("{path}: {e}"))?;
    let prelude = Prelude::standard().map_err(|e| format!("prelude: {e:?}"))?;
    let script = prelude
        .compile_at(
            text.into(),
            (path != "-").then(|| std::path::Path::new(&path)),
            mode.as_deref() == Some("test"),
        )
        .map_err(|e| {
            let source = e.source.as_deref().unwrap_or(std::path::Path::new(&path));
            format!("{}:{:?}: {:?}", source.display(), e.range, e.cause)
        })?;
    if mode.as_deref() == Some("check") {
        return Ok(());
    }
    let result = script
        .run(&mut io::stdout().lock(), depth.unwrap_or(65_536))
        .map_err(|e| match e {
            RunError::Abort(msg) => msg.to_string(),
            RunError::Io(e) => e.to_string(),
            RunError::Timeout => "call depth exceeded (adjust with --depth N)".into(),
            RunError::InvalidImage => "invalid code image".into(),
        })?;
    if print {
        println!("run roots [{}]", result.join(", "));
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
