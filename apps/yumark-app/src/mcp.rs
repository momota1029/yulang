//! One MCP session over newline-delimited JSON-RPC on stdio.
use serde_json::{Map, Value, json};
use std::io::{self, BufRead, Read, Write};

pub trait Host {
    /// Atomically install a new generation. Keep serving the old one on error.
    /// Return true if the published list of tools changed.
    fn refresh(&mut self) -> Result<bool, String>;
    fn tools(&self) -> Vec<Value>;
    /// Validate the arguments against the current tool before running it.
    /// Both successful text and tool errors are visible to the client.
    fn call(&mut self, name: &str, arguments: &Map<String, Value>) -> Result<String, String>;
}

pub fn serve(
    mut input: impl BufRead,
    mut output: impl Write,
    host: &mut impl Host,
) -> io::Result<()> {
    let mut phase = Phase::Initial;
    let mut line = Vec::new();
    loop {
        line.clear();
        // Bound the allocation even when the sender omits the delimiter.
        let read = input
            .by_ref()
            .take(MAX_BYTES as u64 + 2)
            .read_until(b'\n', &mut line)?;
        if read == 0 {
            return Ok(());
        }
        if line.last() == Some(&b'\n') {
            line.pop();
            if line.last() == Some(&b'\r') {
                line.pop();
            }
        } else if read > MAX_BYTES {
            input.skip_until(b'\n')?;
        }
        if line.len() > MAX_BYTES {
            send(
                &mut output,
                error(&Value::Null, -32600, "Message exceeds 1 MiB"),
            )?;
            continue;
        }
        match serde_json::from_slice(&line) {
            Ok(message) => dispatch(message, &mut phase, &mut output, host)?,
            Err(_) => send(&mut output, error(&Value::Null, -32700, "Parse error"))?,
        }
    }
}

const MAX_BYTES: usize = 1024 * 1024;
const VERSION: &str = "2025-11-25";

#[derive(PartialEq)]
enum Phase {
    Initial,
    Negotiated,
    Ready,
}

fn dispatch(
    message: Value,
    phase: &mut Phase,
    out: &mut impl Write,
    host: &mut impl Host,
) -> io::Result<()> {
    let id = message.get("id");
    if id.is_some_and(|id| !(id.is_string() || id.is_i64() || id.is_u64())) {
        return send(out, error(&Value::Null, -32600, "Invalid request ID"));
    }
    let invalid = || error(id.unwrap_or(&Value::Null), -32600, "Invalid request");
    if message["jsonrpc"] != "2.0" {
        return send(out, invalid());
    }
    if message.get("result").is_some() || message.get("error").is_some() {
        // We send no requests. Never run a tool from a response.
        return if message.get("method").is_some() {
            send(out, invalid())
        } else {
            Ok(())
        };
    }
    let Some(method) = message["method"].as_str() else {
        return send(out, invalid());
    };
    let params = message.get("params");
    let Some(id) = id else {
        if method == "notifications/initialized"
            && *phase == Phase::Negotiated
            && params.is_none_or(Value::is_object)
        {
            *phase = Phase::Ready;
        }
        // A notification can never execute a tool or receive a response.
        return Ok(());
    };
    let empty = Map::new();
    let params = match params {
        Some(Value::Object(params)) => params,
        None => &empty,
        _ => return send(out, error(id, -32602, "Expected an object for params")),
    };
    let result = match method {
        "ping" => json!({}),
        "initialize" => {
            if *phase != Phase::Initial {
                return send(out, error(id, -32600, "Already initialized"));
            }
            let info = params.get("clientInfo").unwrap_or(&Value::Null);
            if !params.get("protocolVersion").is_some_and(Value::is_string)
                || !params.get("capabilities").is_some_and(Value::is_object)
                || !info["name"].is_string()
                || !info["version"].is_string()
            {
                return send(
                    out,
                    error(
                        id,
                        -32602,
                        "Expected protocolVersion, capabilities and clientInfo",
                    ),
                );
            }
            *phase = Phase::Negotiated;
            json!({
                "protocolVersion": VERSION,
                "capabilities": {"tools": {"listChanged": true}},
                "serverInfo": {"name": "yumark-app", "version": env!("CARGO_PKG_VERSION")}
            })
        }
        "tools/list" | "tools/call" => {
            if *phase != Phase::Ready {
                return send(out, error(id, -32002, "Server not initialized"));
            }
            match host.refresh() {
                Ok(true) => send(
                    out,
                    json!({"jsonrpc": "2.0", "method": "notifications/tools/list_changed"}),
                )?,
                Ok(false) => {}
                Err(_) => {
                    eprintln!("yumark-app failed to refresh tools, keeping the previous version")
                }
            }
            match tool_request(host, method, params) {
                Ok(result) => result,
                Err(reason) => return send(out, error(id, -32602, reason)),
            }
        }
        _ => return send(out, error(id, -32601, "Method not found")),
    };
    send(out, json!({"jsonrpc": "2.0", "id": id, "result": result}))
}

fn tool_request(
    host: &mut impl Host,
    method: &str,
    params: &Map<String, Value>,
) -> Result<Value, &'static str> {
    let tools = host.tools();
    if method == "tools/list" {
        // This server always returns the whole list, so no cursor is valid.
        if params.contains_key("cursor") {
            return Err("Invalid cursor");
        }
        return Ok(json!({"tools": tools}));
    }

    let name = params
        .get("name")
        .and_then(Value::as_str)
        .ok_or("Expected a tool name")?;
    if !tools.iter().any(|tool| tool["name"] == name) {
        return Err("Unknown tool");
    }
    let result = match params.get("arguments") {
        Some(Value::Object(args)) => host.call(name, args),
        None => host.call(name, &Map::new()),
        _ => Err("Expected an object for arguments".into()),
    };
    let is_error = result.is_err();
    let text = result.unwrap_or_else(|message| message);
    Ok(json!({"content": [{"type": "text", "text": text}], "isError": is_error}))
}

fn error(id: &Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

fn send(out: &mut impl Write, message: Value) -> io::Result<()> {
    writeln!(out, "{message}")?;
    out.flush()
}

#[cfg(test)]
mod tests;
