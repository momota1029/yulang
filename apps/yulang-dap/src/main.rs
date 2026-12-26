//! Single launch per stdio connection. Wait for configuration before
//! entering the VM so even the first initializer can have a breakpoint.
mod inspect;
mod session;
mod source;
mod wire;

use serde_json::{Value, json};
use session::{Action, Session};
use source::Source;
use std::io;
use wire::Connection;

fn main() -> io::Result<()> {
    std::thread::Builder::new()
        .name("yulang-dap".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(serve)?
        .join()
        .map_err(|_| io::Error::other("debug adapter aborted"))?
}

fn serve() -> io::Result<()> {
    let wire = Connection::open()?;
    let mut init = None;
    while let Some(request) = wire.receive()? {
        let args = &request["arguments"];
        match command(&request) {
            "initialize" if init.is_none() => {
                if args["pathFormat"] == "uri" {
                    wire.reply(&request, Err("Yulang requires native file paths".into()))?;
                    continue;
                }
                init = Some(args.clone());
                wire.reply(
                    &request,
                    Ok(json!({
                        "supportsConfigurationDoneRequest": true,
                        "supportsTerminateRequest": true,
                        "supportsEvaluateForHovers": true
                    })),
                )?;
            }
            "launch" if init.is_some() => {
                let client = init.as_ref().unwrap();
                let launch = arguments(&args["args"]).and_then(|argv| {
                    Source::compile(client, args).map(|(source, program)| (argv, source, program))
                });
                let (argv, source, program) = match launch {
                    Ok(parts) => parts,
                    Err(error) => {
                        wire.reply(&request, Err(error))?;
                        continue;
                    }
                };
                let paging = client["supportsVariablePaging"] == true;
                let mut session = Session::new(&wire, source, args, paging);
                wire.event("initialized", json!({}))?;
                while let Some(config) = wire.receive()? {
                    if command(&config) == "configurationDone" {
                        wire.reply(&config, Ok(json!({})))?;
                        wire.reply(&request, Ok(json!({})))?;
                        return session.run(program, &argv);
                    }
                    if let Action::End { disconnect } = session.request(&config, None)? {
                        wire.reply(&request, Err("launch cancelled".into()))?;
                        return session.finish(None, disconnect);
                    }
                }
                return Ok(());
            }
            "disconnect" | "terminate" => {
                wire.reply(&request, Ok(json!({})))?;
                return Ok(());
            }
            _ => wire.reply(
                &request,
                Err("expected initialize followed by launch".into()),
            )?,
        }
    }
    Ok(())
}

fn command(request: &Value) -> &str {
    request["command"].as_str().unwrap_or_default()
}

fn arguments(value: &Value) -> Result<Vec<String>, String> {
    match value {
        Value::Null => Ok(vec![]),
        Value::Array(args) => args
            .iter()
            .map(|v| {
                v.as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| "expected string arguments".into())
            })
            .collect(),
        _ => Err("expected an array of arguments".into()),
    }
}
