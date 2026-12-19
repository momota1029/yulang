use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::time::Duration;

const BOOK: &str = include_str!("../examples/book.yu");
const TIMEOUT: Duration = Duration::from_secs(30);

#[test]
fn a_tab_keeps_its_latest_good_source_and_state_across_requests() {
    let mut tab = Tab::open();
    tab.reject(json!({"op":"reload", "source":"my invalid = ("}));
    tab.reject(json!({"op":"click", "revision":1, "id":"add"}));
    let load = json!({"op":"reload","source":BOOK});
    let initial = tab.exchange(&load);
    check(&initial, 1, "", "章を追加");
    let click = |revision| json!({"op":"click", "revision":revision, "id":"add"});
    check(&tab.exchange(&click(1)), 2, "第1章", "章を追加");

    tab.reject(click(1));
    tab.reject(json!({"op":"click", "revision":2, "id":"outline"}));
    tab.reject(json!({"op":"click", "revision":2, "id":"add","source":BOOK}));
    tab.reject(json!({"op":"reload", "source":"my invalid = ("}));
    tab.reject(
        json!({"op":"reload", "source":BOOK.replace("show_app model.items", "show_app []")}),
    );
    check(&tab.exchange(&click(2)), 3, "第1章\n第2章", "章を追加");

    let edited = BOOK.replace("章を追加]", "さらに追加]");
    let frame = tab.exchange(&json!({"op":"reload","source":edited}));
    check(&frame, 4, "第1章\n第2章", "さらに追加");
    tab.reject(click(3));
    let mut other = Tab::open();
    assert_eq!(other.exchange(&load), initial);
    other.close();
    check(
        &tab.exchange(&click(4)),
        5,
        "第1章\n第2章\n第3章",
        "さらに追加",
    );
    tab.close();
}

fn check(reply: &Value, revision: u64, outline: &str, title: &str) {
    fn find<'a>(nodes: &'a Value, id: &str) -> Option<&'a Value> {
        nodes.as_array()?.iter().find_map(|node| {
            if node["id"] == id {
                Some(node)
            } else {
                find(&node["children"], id)
            }
        })
    }
    assert_eq!(reply["revision"], revision, "{reply}");
    assert_eq!(reply.as_object().unwrap().len(), 2);
    assert_eq!(find(&reply["screen"], "outline").unwrap()["value"], outline);
    assert_eq!(find(&reply["screen"], "add").unwrap()["title"], title);
}

struct Tab {
    child: Child,
    lines: Receiver<String>,
}

impl Tab {
    fn open() -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yumark-app"))
            .arg("desk")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let output = child.stdout.take().unwrap();
        let (tx, lines) = mpsc::sync_channel(1);
        std::thread::spawn(move || {
            for line in BufReader::new(output).lines() {
                if tx.send(line.unwrap()).is_err() {
                    break;
                }
            }
        });
        Self { child, lines }
    }

    fn exchange(&mut self, request: &Value) -> Value {
        let input = self.child.stdin.as_mut().unwrap();
        writeln!(input, "{request}").unwrap();
        input.flush().unwrap();
        let line = self.lines.recv_timeout(TIMEOUT).expect("desk reply");
        serde_json::from_str(&line).unwrap()
    }

    fn reject(&mut self, request: Value) {
        let reply = self.exchange(&request);
        assert_eq!(reply.as_object().unwrap().len(), 1, "{reply}");
        assert!(
            reply["error"].as_str().is_some_and(|s| !s.is_empty()),
            "{reply}"
        );
    }

    fn close(mut self) {
        drop(self.child.stdin.take());
        assert_eq!(
            self.lines.recv_timeout(TIMEOUT),
            Err(RecvTimeoutError::Disconnected)
        );
        assert!(self.child.wait().unwrap().success());
    }
}

impl Drop for Tab {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
