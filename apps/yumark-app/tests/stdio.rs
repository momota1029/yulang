use serde_json::{Value, json};
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

#[test]
fn serving_keeps_the_outline_across_a_failed_and_a_successful_reload() {
    let source = include_str!("../examples/book.yu");
    let mut server = Book::start(source);
    server.send(json!({
        "jsonrpc": "2.0", "id": 1, "method": "initialize",
        "params": {
            "protocolVersion": "2025-11-25", "capabilities": {},
            "clientInfo": {"name": "book-test", "version": "1"}
        }
    }));
    let init = server.result(1);
    assert_eq!(init["protocolVersion"], "2025-11-25");
    assert_eq!(init["capabilities"]["tools"]["listChanged"], true);
    server.send(json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));

    let description = "目次に章を追加する。";
    server.check_tool(2, description, false);
    let first = server.add(3, "序論", "序論");
    let rejected = server.call(4, json!(42));
    assert_eq!(rejected["isError"], true, "{rejected}");

    fs::write(&server.path, "my broken = (").unwrap();
    let second = server.add(5, "実験", "序論\n実験");
    assert!(second > first);

    let updated = "目次の末尾に新しい章を追加する。";
    fs::write(&server.path, source.replace(description, updated)).unwrap();
    server.check_tool(6, updated, true);
    let third = server.add(7, "考察", "序論\n実験\n考察");
    assert!(third > second);

    drop(server.child.stdin.take());
    assert_eq!(
        server.lines.recv_timeout(TIMEOUT),
        Err(RecvTimeoutError::Disconnected)
    );
    assert!(server.child.wait().unwrap().success());
}

const TIMEOUT: Duration = Duration::from_secs(30);

struct Book {
    path: PathBuf,
    child: Child,
    lines: Receiver<String>,
}

impl Book {
    fn start(source: &str) -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("yumark-book-{}-{nonce}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("book.yu");
        fs::write(&path, source).unwrap();
        let mut child = Command::new(env!("CARGO_BIN_EXE_yumark-app"))
            .arg("serve")
            .arg(&path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();

        // Bound each wait even if a regression leaves the reply buffered.
        let stdout = child.stdout.take().unwrap();
        let (tx, lines) = mpsc::sync_channel(4);
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                if tx.send(line.unwrap()).is_err() {
                    break;
                }
            }
        });
        Self { path, child, lines }
    }

    fn send(&mut self, message: Value) {
        let input = self.child.stdin.as_mut().unwrap();
        writeln!(input, "{message}").unwrap();
        input.flush().unwrap();
    }

    fn receive(&self) -> Value {
        let line = self.lines.recv_timeout(TIMEOUT).expect("MCP reply");
        serde_json::from_str(&line).unwrap_or_else(|e| panic!("invalid MCP line {line:?}: {e}"))
    }

    fn result(&self, id: u32) -> Value {
        let mut reply = self.receive();
        assert_eq!(reply["jsonrpc"], "2.0");
        assert_eq!(reply["id"], id, "{reply}");
        assert!(reply["result"].is_object(), "{reply}");
        reply["result"].take()
    }

    fn check_tool(&mut self, id: u32, description: &str, changed: bool) {
        self.send(json!({"jsonrpc":"2.0","id":id,"method":"tools/list"}));
        if changed {
            let notice = self.receive();
            assert_eq!(
                notice["method"], "notifications/tools/list_changed",
                "{notice}"
            );
            assert!(notice.get("id").is_none());
        }
        let listing = self.result(id);
        let tool = listing["tools"]
            .as_array()
            .unwrap()
            .iter()
            .find(|tool| tool["name"] == "add_chapter")
            .expect("add_chapter");
        assert_eq!(tool["description"], description);
        assert_eq!(
            tool["inputSchema"]["properties"]["title"]["description"],
            "新しい章の題名。"
        );
    }

    fn call(&mut self, id: u32, title: Value) -> Value {
        self.send(json!({
            "jsonrpc":"2.0", "id":id, "method":"tools/call",
            "params":{"name":"add_chapter", "arguments":{"title":title}}
        }));
        self.result(id)
    }

    fn add(&mut self, id: u32, title: &str, expected_outline: &str) -> u64 {
        let result = self.call(id, json!(title));
        assert_eq!(result["isError"], false, "{result}");
        let text = &result["content"][0];
        assert_eq!(text["type"], "text");
        let book: Value = serde_json::from_str(text["text"].as_str().unwrap()).unwrap();
        fn outline(nodes: &Value) -> Option<&Value> {
            nodes.as_array()?.iter().find_map(|node| {
                if node["kind"] == "editor" && node["id"] == "outline" {
                    Some(node)
                } else {
                    outline(&node["children"])
                }
            })
        }
        let outline = outline(&book["screen"]).expect("outline editor");
        assert_eq!(outline["value"], expected_outline);
        let revision = book["revision"].as_u64().unwrap();
        assert!(revision > 0);
        revision
    }
}

impl Drop for Book {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = fs::remove_file(&self.path);
        let _ = fs::remove_dir(self.path.parent().unwrap());
    }
}
