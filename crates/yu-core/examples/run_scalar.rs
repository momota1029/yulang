//! Compile a Yulang module or load its entire scalar program without a parser.
use std::{io, process::ExitCode};
use yu_core::mono::{Outcome, Value, direct::ModuleImage};

#[cfg(feature = "syntax")]
#[path = "run_scalar/check.rs"]
mod comparison;

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mode = args.next();
    let (program, depth) = if mode.as_deref() == Some("--run") {
        let module: ModuleImage =
            serde_json::from_reader(io::stdin().lock()).map_err(|e| e.to_string())?;
        (
            module.link().map_err(|e| format!("link error {e:?}"))?,
            args.next(),
        )
    } else {
        #[cfg(not(feature = "syntax"))]
        return Err("expected --run [depth]".into());
        #[cfg(feature = "syntax")]
        {
            if args.next().is_some() {
                return Err("unexpected command arguments".into());
            }
            let lib = yu_core::effect::nominal::syntax::Prelude::standard()
                .map_err(|e| format!("{e:?}"))?;
            if mode.as_deref() == Some("--check") {
                comparison::check(lib);
                return Ok(());
            }
            let src = io::read_to_string(io::stdin().lock()).map_err(|e| e.to_string())?;
            let code = lib
                .compile_scalar(src.into())
                .map_err(|e| format!("{:?} at {:?}", e.cause, e.range))?;
            if mode.as_deref() == Some("--emit") {
                serde_json::to_writer(io::stdout().lock(), &code.into_module())
                    .map_err(|e| e.to_string())?;
                println!();
                return Ok(());
            }
            (code.link().map_err(|e| format!("link error {e:?}"))?, mode)
        }
    };
    if args.next().is_some() {
        return Err("unexpected command arguments".into());
    }
    let depth = depth
        .as_deref()
        .unwrap_or("65536")
        .parse()
        .map_err(|_| "expected a call depth")?;
    #[cfg(feature = "jit")]
    let program = program.jit().map_err(|e| format!("JIT error {e:?}"))?;
    match program.run(depth) {
        Outcome::Ok(Value::Num(n)) => println!("{n}"),
        Outcome::Ok(Value::Bit(b)) => println!("{b}"),
        Outcome::Timeout => return Err("call depth exceeded".into()),
        Outcome::Stuck => return Err("invalid scalar execution".into()),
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
