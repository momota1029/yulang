//! Execute a checked Yulang source file with the standard prelude.
use std::{env, fs, io, process::ExitCode};
use yu_core::effect::nominal::syntax::{Prelude, script::RunError};

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let mode = args.next();
    let usage = "usage: yulang run [--print-roots] FILE | yulang check FILE";
    let mut path = args.next();
    let print = path.as_deref() == Some("--print-roots");
    if print {
        path = args.next();
    }
    let path = path.ok_or(usage)?;
    if args.next().is_some()
        || !(mode.as_deref() == Some("run") || mode.as_deref() == Some("check") && !print)
    {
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
        .compile_script(text.into())
        .map_err(|e| format!("{path}:{:?}: {:?}", e.range, e.cause))?;
    if mode.as_deref() == Some("check") {
        return Ok(());
    }
    let result = script
        .run(&mut io::stdout().lock(), 65536)
        .map_err(|e| match e {
            RunError::Abort(msg) => msg.to_string(),
            RunError::Io(e) => e.to_string(),
            RunError::Timeout => "execution budget exceeded".into(),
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
