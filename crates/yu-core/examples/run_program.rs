//! Emit a specialized image or load it without parsing or solving again.
use std::{io, process::ExitCode};
use yu_core::{
    fatal::Exit,
    recursive::branch::{Image, Outcome, Value},
};

#[cfg(feature = "syntax")]
use yu_core::{effect::nominal::syntax::Prelude, interval::Base, recursive::branch::Program};

#[cfg(feature = "syntax")]
#[path = "run_program/check.rs"]
mod comparison;

#[cfg(feature = "syntax")]
#[path = "run_program/consumers.rs"]
mod consumers;

#[cfg(feature = "syntax")]
#[path = "run_program/lists.rs"]
mod lists;

#[cfg(feature = "syntax")]
#[path = "run_program/script_lists.rs"]
mod script_lists;

#[cfg(feature = "syntax")]
fn result(p: &Program) -> String {
    p.image().result_type(0, Base::Bool).expect("closed entry")
}

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mode = args.next();
    if mode.as_deref() == Some("--run") {
        let depth = args.next();
        if args.next().is_some() {
            return Err("expected --run [depth]".into());
        }
        let image: Image =
            serde_json::from_reader(io::stdin().lock()).map_err(|e| e.to_string())?;
        let program = image
            .link()
            .map_err(|e| format!("invalid image at {e:?}"))?;
        return execute(program.run(0, Value::Bit(false), limit(depth)?));
    }
    if args.next().is_some() {
        return Err("unexpected command arguments".into());
    }
    #[cfg(not(feature = "syntax"))]
    return Err("expected --run [depth]".into());
    #[cfg(feature = "syntax")]
    compile(mode)
}

#[cfg(feature = "syntax")]
fn compile(mode: Option<String>) -> Result<(), String> {
    let lib = Prelude::standard().map_err(|e| format!("{e:?}"))?;
    if mode.as_deref() == Some("--check-script-lists") {
        return script_lists::check(lib, 147);
    }
    if mode.as_deref() == Some("--check-script-fair") {
        return script_lists::check(lib, 289);
    }
    if mode.as_deref() == Some("--check-script-bind") {
        return script_lists::check(lib, 963);
    }
    if mode.as_deref() == Some("--check-script-layout") {
        return script_lists::check_with_rejections(lib, 224, 112);
    }
    if mode.as_deref() == Some("--check-script-origin") {
        return script_lists::origins(lib, 90);
    }
    if mode.as_deref() == Some("--check-script-reinstall") {
        return script_lists::origins(lib, 64);
    }
    if mode.as_deref() == Some("--check-script-slice") {
        return script_lists::origins(lib, 78);
    }
    if mode.as_deref() == Some("--check-script-poly") {
        return script_lists::check(lib, 192);
    }
    if mode.as_deref() == Some("--check-script-packets") {
        return script_lists::check(lib, 144);
    }
    if mode.as_deref() == Some("--check-script-errors") {
        return script_lists::check(lib, 96);
    }
    if mode.as_deref() == Some("--check-script-echo") {
        return script_lists::check_with_rejections(lib, 96, 54);
    }
    if mode.as_deref() == Some("--check-script-families") {
        return script_lists::families(lib);
    }
    if mode.as_deref() == Some("--check-script-ports") {
        return script_lists::check_with_rejections(lib, 44, 96);
    }
    if mode.as_deref() == Some("--check-lists") {
        lists::check(lib);
        return Ok(());
    }
    if mode.as_deref() == Some("--check-consumers") {
        consumers::check(lib);
        return Ok(());
    }
    if mode.as_deref() == Some("--check") {
        comparison::check(lib);
        return Ok(());
    }
    let src = io::read_to_string(io::stdin().lock()).map_err(|e| e.to_string())?;
    let p = lib
        .compile_program(src.into())
        .map_err(|e| format!("{:?} at {:?}", e.cause, e.range))?;
    if mode.as_deref() == Some("--type") {
        println!("{}", result(&p));
        return Ok(());
    }
    if mode.as_deref() == Some("--emit") {
        serde_json::to_writer(io::stdout().lock(), p.image()).map_err(|e| e.to_string())?;
        println!();
        return Ok(());
    }
    execute(p.run(0, Value::Bit(false), limit(mode)?))
}

fn limit(s: Option<String>) -> Result<usize, String> {
    s.as_deref()
        .unwrap_or("65536")
        .parse()
        .map_err(|_| "expected a call depth".into())
}

fn execute(result: Option<Exit<Outcome>>) -> Result<(), String> {
    match result {
        Some(Exit::Return(Outcome::Value(v))) => println!("{v}"),
        Some(Exit::Return(Outcome::Tagged { name, payload, .. })) => match payload {
            Some(v) => println!("{name} {v}"),
            None => println!("{name}"),
        },
        Some(Exit::Return(Outcome::Timeout)) => {
            return Err("execution limit exceeded (call depth or handler steps)".into());
        }
        Some(Exit::Abort(msg)) => return Err(msg.to_string()),
        None => return Err("invalid program".into()),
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
