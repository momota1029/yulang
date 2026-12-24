use std::{env, io, process::ExitCode};
use yumark_app::{FileApp, desk, mcp};

#[cfg(not(target_arch = "wasm32"))]
mod publish;

fn main() -> ExitCode {
    match std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(run)
        .map_err(|e| e.to_string())
        .and_then(|t| t.join().map_err(|_| "app thread failed".to_owned()))
        .and_then(|r| r)
    {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("yumark-app: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let usage = "usage: yumark-app desk | desk-v3 | serve FILE | show FILE | precompute FILE | click FILE BUTTON... | paper ... | web ...";
    let mut args = env::args_os().skip(1);
    let command = args.next().ok_or(usage)?;
    #[cfg(not(target_arch = "wasm32"))]
    if command == "paper" || command == "web" {
        return publish::run(command == "paper", args).map_err(|e| format!("{e:#}"));
    }
    if command == "desk" || command == "desk-v3" {
        if args.len() != 0 {
            return Err(usage.to_owned());
        }
        let (input, output) = (io::stdin().lock(), io::stdout().lock());
        return if command == "desk-v3" {
            desk::serve_v3(input, output)
        } else {
            desk::serve(input, output)
        }
        .map_err(|e| e.to_string());
    }
    let entry = args.next().ok_or(usage)?;
    let mut app = FileApp::open(entry)?;
    match command.to_str() {
        Some("serve") if args.len() == 0 => {
            mcp::serve(io::stdin().lock(), io::stdout().lock(), &mut app).map_err(|e| e.to_string())
        }
        Some("show") if args.len() == 0 => {
            println!("{}", app.snapshot());
            Ok(())
        }
        Some("precompute") if args.len() == 0 => {
            let pages = app.app.precompute()?;
            serde_json::to_writer(io::stdout().lock(), &pages).map_err(|e| e.to_string())
        }
        Some("click") if args.len() > 0 => {
            for id in args {
                app.app.click(
                    app.app.revision(),
                    id.to_str().ok_or("button id must be UTF-8")?,
                )?;
            }
            println!("{}", app.snapshot());
            Ok(())
        }
        _ => Err(usage.to_owned()),
    }
}
