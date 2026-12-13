//! Emit one reusable enum function or call a stored image with a
//! stream of arguments. Execution does not depend on the syntax crate.
use serde::Deserialize;
use std::{
    io::{self, BufRead},
    process::ExitCode,
};
use yu_core::{
    effect::nominal::{Key, runtime},
    fatal::Exit,
    mono::Value,
};

#[cfg(feature = "syntax")]
#[path = "run_dynamic/compiler.rs"]
mod compiler;
#[cfg(feature = "syntax")]
#[path = "run_dynamic/instances.rs"]
mod instances;

#[derive(Deserialize)]
struct Call {
    owner: usize,
    tag: usize,
    payload: Option<Value>,
    args: Vec<Value>,
}

impl Call {
    fn key(&self) -> Key {
        Key {
            owner: self.owner,
            tag: self.tag,
        }
    }
}

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        #[cfg(feature = "syntax")]
        Some("--emit") => return compiler::emit(args),
        #[cfg(feature = "syntax")]
        Some("--check") => return compiler::check(),
        #[cfg(feature = "syntax")]
        Some("--check-instances") => return instances::check(),
        Some("--run") if args.next().is_none() => {}
        _ => return Err("expected --run, or --emit PARAMS ARGS with the syntax feature".into()),
    }
    let mut lines = io::stdin().lock().lines();
    let header = lines
        .next()
        .ok_or("missing image")?
        .map_err(|e| e.to_string())?;
    let image: runtime::Image = serde_json::from_str(&header).map_err(|e| e.to_string())?;
    let program = image.link().map_err(|e| format!("link error {e:?}"))?;
    #[cfg(feature = "jit")]
    let program = program.jit().map_err(|e| format!("JIT error {e:?}"))?;
    for line in lines {
        let call: Call =
            serde_json::from_str(&line.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        match program.run(call.key(), call.payload.as_ref(), &call.args) {
            Ok(Exit::Return(Value::Num(n))) => println!("{n}"),
            Ok(Exit::Return(Value::Bit(b))) => println!("{b}"),
            Ok(Exit::Abort(msg)) => return Err(msg.to_string()),
            Err(e) => return Err(format!("invalid call {e:?}")),
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
