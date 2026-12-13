//! Infer the type of a branching program or execute it with a bounded stack.
use std::{io, process::ExitCode};
use yu_core::{
    effect::nominal::syntax::Prelude,
    fatal::Exit,
    interval::Base,
    recursive::branch::{Outcome, Program, Union, Value},
};

#[path = "run_program/check.rs"]
mod comparison;

fn result(p: &Program) -> String {
    p.signature(0)
        .and_then(|s| s.apply(Union::atom(Base::Bool)))
        .expect("closed entry")
        .to_string()
}

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mode = args.next();
    if args.next().is_some() {
        return Err("expected --type, --check or a call depth".into());
    }
    let lib = Prelude::standard().map_err(|e| format!("{e:?}"))?;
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
    let depth = mode
        .as_deref()
        .unwrap_or("65536")
        .parse()
        .map_err(|_| "expected a call depth")?;
    match p.run(0, Value::Bit(false), depth) {
        Some(Exit::Return(Outcome::Value(v))) => println!("{v}"),
        Some(Exit::Return(Outcome::Timeout)) => return Err("call depth exceeded".into()),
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
