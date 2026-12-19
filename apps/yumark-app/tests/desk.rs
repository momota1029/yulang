use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::time::Duration;

const BOOK: &str = include_str!("../examples/book.yu");
const STUDIO: &str = include_str!("../examples/studio.yu");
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
    tab.reject(json!({"op":"reload", "source":BOOK.replace("show_app state", "show_app []")}));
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
    assert_eq!(reply.as_object().unwrap().len(), 3);
    let tools = reply["tools"].as_array().unwrap();
    assert_eq!(tools.len(), 4);
    for (id, name) in [
        ("outline", "edit_outline"),
        ("manuscript", "edit_manuscript"),
    ] {
        let edit = tools.iter().find(|t| t["name"] == name).unwrap();
        assert_eq!(edit["inputSchema"]["required"], json!(["text"]));
        assert_eq!(edit["inputSchema"]["properties"]["text"]["type"], "string");
        assert_eq!(find(&reply["screen"], id).unwrap()["action"], name);
    }
    assert!(
        find(&reply["screen"], "status")
            .unwrap()
            .get("action")
            .is_none()
    );
    let roots = reply["screen"].as_array().unwrap();
    assert_eq!(roots.len(), 3);
    assert_eq!(
        roots[0],
        json!({
            "kind":"workspace",
            "children":[
                {"kind":"text","text":"原稿"},
                {"kind":"editor","id":"manuscript","value":"","action":"edit_manuscript"}
            ]
        })
    );
    assert_eq!(roots[1]["kind"], "inbox");
    assert_eq!(roots[1]["id"], "tasks");
    assert_eq!(roots[1]["title"], "作業");
    let tasks = roots[1]["children"].as_array().unwrap();
    assert_eq!(tasks.len(), 4);
    assert_eq!(tasks[0]["kind"], "row");
    assert_eq!(tasks[0]["id"], "actions");
    let add = find(&tasks[0]["children"], "add").unwrap();
    assert_eq!(add["kind"], "button");
    assert_eq!(add["action"], "add_chapter");
    assert_eq!(add["title"], title);
    assert_eq!(tasks[1]["kind"], "editor");
    assert_eq!(tasks[1]["id"], "status");
    assert_eq!(tasks[2], json!({"kind":"text","text":"目次"}));
    assert_eq!(tasks[3]["kind"], "editor");
    assert_eq!(tasks[3]["id"], "outline");
    assert_eq!(tasks[3]["value"], outline);
    assert_eq!(
        roots[2],
        json!({
            "kind":"inbox", "id":"chapters", "title":"章一覧",
            "children":[{"kind":"editor","id":"chapters-list","value":outline}]
        })
    );
    assert_eq!(find(&reply["screen"], "outline").unwrap()["value"], outline);
    assert_eq!(find(&reply["screen"], "add").unwrap()["title"], title);
}

struct Tab {
    child: Child,
    lines: Receiver<String>,
}

impl Tab {
    fn open() -> Self {
        Self::start("desk")
    }

    fn start(mode: &str) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_yumark-app"))
            .arg(mode)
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
        assert!(line.len() < (8 << 20), "expected room for the final LF");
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

#[test]
fn revisions_cover_edits_calls_and_clicks_in_the_same_tab() {
    let mut tab = Tab::open();
    let edit = |revision, value: &str| json!({"op":"edit","id":"outline","revision":revision,"value":value});
    let call = |revision| json!({"op":"call","name":"add_chapter","revision":revision,"arguments":{"title":"実験"}});

    tab.reject(edit(1, "before reload"));
    tab.reject(call(1));
    let initial = tab.exchange(&json!({"op":"reload","source":BOOK}));
    check(&initial, 1, "", "章を追加");

    tab.reject(json!({"op":"edit","revision":1,"id":"status","value":"read-only"}));
    tab.reject(json!({"op":"edit","revision":1,"id":"outline","value":2}));
    tab.reject(json!({"op":"edit","revision":1,"id":"outline","value":"","action":"add_chapter"}));
    let edited = tab.exchange(&edit(1, "序論\n方法"));
    check(&edited, 2, "序論\n方法", "章を追加");
    assert_eq!(edited["tools"], initial["tools"]);

    tab.reject(edit(1, "stale"));
    tab.reject(call(1));
    tab.reject(json!({"op":"call","revision":2,"name":"book","arguments":{}}));
    tab.reject(json!({"op":"call","revision":2,"name":"add_chapter","arguments":{"title":false}}));
    check(&tab.exchange(&call(2)), 3, "序論\n方法\n実験", "章を追加");
    tab.reject(edit(2, "stale"));
    let clicked = tab.exchange(&json!({"op":"click","id":"add","revision":3}));
    check(&clicked, 4, "序論\n方法\n実験\n第4章", "章を追加");
    check(&tab.exchange(&edit(4, "")), 5, "", "章を追加");
    tab.close();
}

#[test]
fn oversized_replies_never_publish_a_new_program_or_frame() {
    // The source fits on one small request line. Each tool exposes the
    // same large description, so the JSON reply grows 32 times faster.
    let source = |bytes| {
        let aliases = (1..32)
            .map(|i| format!("    mcp::tool \"alias_{i}\" add_chapter\n"))
            .collect::<String>();
        BOOK.replace("目次に章を追加する。", &"d".repeat(bytes))
            .replace("my tools() =\n", &format!("my tools() =\n{aliases}"))
    };
    let too_large = json!({"op":"reload", "source":source(256 * 1024)});
    let mut tab = Tab::open();
    let overflow = |response: Value| {
        assert_eq!(
            response.get("error"),
            Some(&json!("desk response exceeds 8 MiB"))
        );
        assert_eq!(response.as_object().unwrap().len(), 1);
    };
    overflow(tab.exchange(&too_large));
    tab.reject(json!({"op":"click","revision":1,"id":"add"}));

    check(
        &tab.exchange(&json!({"op":"reload","source":BOOK})),
        1,
        "",
        "章を追加",
    );
    let click = |revision| json!({"op":"click","id":"add","revision":revision});
    check(&tab.exchange(&click(1)), 2, "第1章", "章を追加");
    overflow(tab.exchange(&too_large));
    check(&tab.exchange(&click(2)), 3, "第1章\n第2章", "章を追加");

    // Leave room for the current screen, then grow it with escaped data.
    let almost_full = json!({"op":"reload", "source":source(254 * 1024)});
    let accepted = tab.exchange(&almost_full);
    assert_eq!(accepted["revision"], 4, "{:?}", accepted.get("error"));
    assert_eq!(accepted["tools"].as_array().unwrap().len(), 35);
    let edit = json!({"op":"edit","revision":4,"id":"outline","value":"\"".repeat(48 * 1024)});
    overflow(tab.exchange(&edit));
    // A small event can still use the same revision and the previous list.
    assert_eq!(tab.exchange(&click(4))["revision"], 5);
    check(
        &tab.exchange(&json!({"op":"reload","source":BOOK})),
        6,
        "第1章\n第2章\n第3章",
        "章を追加",
    );
    tab.close();
}

#[test]
fn desk_v3_restores_confirmed_notes_without_replaying_actions() {
    let start = json!({"op":"resume", "source":STUDIO, "state":[]});
    let mut legacy = Tab::open();
    legacy.reject(start.clone());
    legacy.close();

    let mut tab = Tab::start("desk-v3");
    let initial = tab.exchange(&start);
    assert_eq!(initial["revision"], 1, "{initial}");
    assert_eq!(initial["state"], json!(["", "0"]));
    assert_eq!(
        initial["screen"][0],
        json!({
            "kind":"workspace", "children":[{"kind":"editor","id":"manuscript","value":""}]
        })
    );
    let notes = &initial["screen"][1];
    assert_eq!(notes["id"], "notes");
    assert_eq!(notes["title"], "ノート");
    assert_eq!(
        notes["children"][1],
        json!({
            "kind":"editor","id":"memo","value":"","action":"edit_memo"
        })
    );
    let memo = "句読点を統一\n\"はじめに\" を再読";
    let edited = tab.exchange(&json!({"op":"edit","revision":1,"id":"memo","value":memo}));
    assert_eq!(edited["state"], json!([memo, "0"]));
    let saved = tab.exchange(&json!({"op":"click","revision":2,"id":"add"}));
    assert_eq!(saved["revision"], 3);
    assert_eq!(saved["state"], json!([memo, "1"]));
    assert_eq!(saved["screen"][1]["children"][1]["value"], memo);
    assert_eq!(saved["screen"][1]["children"][3]["value"], "1 件");
    let checkpoint = json!({"op":"resume","source":STUDIO,"state":saved["state"]});
    let more = tab.exchange(&json!({
        "op":"call","revision":3,"name":"adjust_checks","arguments":{"delta":1}
    }));
    assert_eq!(more["state"], json!([memo, "2"]));
    // A server conflict can discard an unconfirmed local edit.
    let mut expected = saved;
    expected["revision"] = json!(5);
    assert_eq!(tab.exchange(&checkpoint), expected);
    tab.close();

    let mut other = Tab::start("desk-v3");
    expected["revision"] = json!(1);
    assert_eq!(other.exchange(&checkpoint), expected);
    let done = other.exchange(&json!({"op":"click","revision":1,"id":"remove"}));
    assert_eq!(done, edited);
    other.close();
}

#[test]
fn desk_v3_rejects_bad_checkpoints_without_losing_the_active_definition() {
    let mut tab = Tab::start("desk-v3");
    let bad = json!({"op":"resume","source":STUDIO,"state":["memo","-1"]});
    let not_started = tab.exchange(&bad);
    assert!(not_started["error"].is_string());
    assert_eq!(not_started["state"], json!([]));

    let initial = tab.exchange(&json!({"op":"reload","source":STUDIO}));
    assert_eq!(initial["state"], json!(["", "0"]));
    let state = json!(["校正中", "1"]);
    let updated = STUDIO.replace("[1 件追加]", "[追加]");
    let current = tab.exchange(&json!({"op":"resume","source":updated,"state":state}));
    assert_eq!(current["revision"], 2, "{current}");
    assert_eq!(current["state"], state);
    assert_eq!(
        current["screen"][1]["children"][4]["children"][0]["title"],
        "追加"
    );

    for request in [
        bad,
        json!({"op":"resume","source":STUDIO,"state":vec!["";4097]}),
        json!({"op":"resume","source":STUDIO,"state":["old",1]}),
        json!({"op":"resume","source":STUDIO.replace("show_app [model.memo, model.count.show]", "show_app []"),"state":state}),
        json!({"op":"resume","source":"my invalid = (","state":state}),
        json!({"op":"edit","revision":2,"id":"manuscript","value":"native only"}),
        json!({"op":"click","revision":1,"id":"add"}),
        json!({"op":"call","revision":2,"name":"adjust_checks","arguments":{"delta":0}}),
    ] {
        let reply = tab.exchange(&request);
        assert_eq!(reply.as_object().unwrap().len(), 2, "{reply}");
        assert!(reply["error"].is_string(), "{reply}");
        assert_eq!(reply["state"], state);
    }
    let next = tab.exchange(&json!({"op":"click","revision":2,"id":"add"}));
    assert_eq!(next["state"], json!(["校正中", "2"]));
    assert_eq!(next["revision"], 3);
    assert_eq!(
        next["screen"][1]["children"][4]["children"][0]["title"],
        "追加"
    );
    tab.close();
}
