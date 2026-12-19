//! One stdio connection. Process requests and notifications in stream
//! order so a query always observes the last accepted document version.
mod features;
mod headings;
mod positions;
mod workspace;

use serde_json::{Value, json};
use std::io::{self, BufRead, Write};

fn main() -> io::Result<()> {
    std::thread::Builder::new()
        .name("yulang-lsp".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(|| serve(io::stdin().lock(), io::stdout().lock()))?
        .join()
        .map_err(|_| io::Error::other("language server aborted"))?
}

fn serve(mut input: impl BufRead, mut out: impl Write) -> io::Result<()> {
    let mut workspace = workspace::Workspace::default();
    let mut initialized = false;
    let mut shutdown = false;
    while let Some(body) = read_frame(&mut input)? {
        let Ok(message) = serde_json::from_slice::<Value>(&body) else {
            send(&mut out, error(Value::Null, -32700, "Parse error"))?;
            continue;
        };
        let method = message["method"].as_str().unwrap_or_default();
        let params = &message["params"];
        if method == "exit" {
            return if shutdown {
                Ok(())
            } else {
                Err(io::Error::other("exit before shutdown"))
            };
        }
        if let Some(id) = message.get("id").cloned() {
            let result = match method {
                "initialize" if !initialized => {
                    initialized = true;
                    workspace.hierarchical_symbols = params["capabilities"]["textDocument"]
                        ["documentSymbol"]["hierarchicalDocumentSymbolSupport"]
                        .as_bool()
                        .unwrap_or(false);
                    json!({"serverInfo":{"name":"yulang-lsp","version":env!("CARGO_PKG_VERSION")},
                    "capabilities":{
                        "positionEncoding":"utf-16",
                        "textDocumentSync":{"openClose":true,"change":2,"save":true},
                        "hoverProvider":true, "definitionProvider":true, "referencesProvider":true,
                        "documentSymbolProvider":true,
                        "completionProvider":{"resolveProvider":false,"triggerCharacters":[".",":","\\"]},
                        "semanticTokensProvider":{
                            "legend":{"tokenTypes":features::LEGEND,"tokenModifiers":["declaration"]},
                            "full":true,"range":false
                        }
                    }})
                }
                _ if !initialized => {
                    send(&mut out, error(id, -32002, "Server not initialized"))?;
                    continue;
                }
                _ if shutdown || method == "initialize" => {
                    send(&mut out, error(id, -32600, "Invalid request"))?;
                    continue;
                }
                "shutdown" => {
                    shutdown = true;
                    Value::Null
                }
                "textDocument/hover"
                | "textDocument/definition"
                | "textDocument/references"
                | "textDocument/documentSymbol"
                | "textDocument/completion"
                | "textDocument/semanticTokens/full" => {
                    workspace.query(method, params).unwrap_or(Value::Null)
                }
                _ => {
                    send(&mut out, error(id, -32601, "Method not found"))?;
                    continue;
                }
            };
            send(&mut out, json!({"jsonrpc":"2.0","id":id,"result":result}))?;
        } else if initialized && !shutdown {
            for event in workspace.notify(method, params) {
                send(&mut out, event)?;
            }
        }
    }
    Ok(())
}

fn error(id: Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc":"2.0","id":id,"error":{"code":code,"message":message}})
}

fn send(out: &mut impl Write, message: Value) -> io::Result<()> {
    let body = serde_json::to_vec(&message)?;
    write!(out, "Content-Length: {}\r\n\r\n", body.len())?;
    out.write_all(&body)?;
    out.flush()
}

fn read_frame(input: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
    let mut length = None;
    let mut line = String::new();
    loop {
        line.clear();
        if input.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        if line.trim().is_empty() {
            break;
        }
        if let Some((key, value)) = line.split_once(':')
            && key.eq_ignore_ascii_case("content-length")
        {
            length = value.trim().parse::<usize>().ok();
        }
    }
    let len = length
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length"))?;
    let mut body = Vec::new();
    body.try_reserve_exact(len).map_err(io::Error::other)?;
    body.resize(len, 0);
    input.read_exact(&mut body)?;
    Ok(Some(body))
}
