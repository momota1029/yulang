use super::*;
use std::collections::VecDeque;
use std::io::BufReader;

#[derive(Default)]
struct Fixture {
    updates: VecDeque<Result<bool, String>>,
    changed: bool,
    calls: usize,
}

impl Host for Fixture {
    fn refresh(&mut self) -> Result<bool, String> {
        let update = self.updates.pop_front().unwrap_or(Ok(false))?;
        self.changed |= update;
        Ok(update)
    }

    fn tools(&self) -> Vec<Value> {
        let name = if self.changed { "updated" } else { "echo" };
        vec![json!({"name": name, "inputSchema": {"type": "object"}})]
    }

    fn call(&mut self, name: &str, arguments: &Map<String, Value>) -> Result<String, String> {
        self.calls += 1;
        match arguments.get("text") {
            None => Ok(name.to_owned()),
            Some(Value::String(value)) => Ok(value.clone()),
            Some(_) => Err("text must be a string".into()),
        }
    }
}

const INITIALIZE: &str = r#"{"jsonrpc":"2.0","id":"init","method":"initialize","params":{"protocolVersion":"2025-06-18","clientInfo":{"name":"test","version":"1"},"capabilities":{}}}"#;
const READY: &str = r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#;

fn exchange(host: &mut Fixture, lines: &[&str]) -> Vec<Value> {
    let input = lines.join("\r\n") + "\r\n";
    let mut output = Vec::new();
    serve(BufReader::new(input.as_bytes()), &mut output, host).unwrap();
    assert_eq!(output.last(), Some(&b'\n'));
    String::from_utf8(output)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn negotiation_precedes_tool_requests_and_notifications_never_invoke_tools() {
    let mut host = Fixture::default();
    let messages = exchange(
        &mut host,
        &[
            READY,
            r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{}}"#,
            INITIALIZE,
            r#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"echo"}}"#,
            READY,
            r#"{"jsonrpc":"2.0","method":"tools/call","params":{"name":"echo"}}"#,
            r#"{"jsonrpc":"2.0","method":"notifications/unknown"}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"initialize","params":{}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"echo"}}"#,
        ],
    );
    assert_eq!(messages.len(), 6);
    assert_eq!(messages[0]["error"]["code"], -32602);
    assert_eq!(messages[1]["id"], "init");
    assert_eq!(messages[1]["result"]["protocolVersion"], "2025-11-25");
    assert_eq!(
        messages[1]["result"]["capabilities"]["tools"]["listChanged"],
        true
    );
    assert_eq!(messages[2], json!({"jsonrpc":"2.0","id":1,"result":{}}));
    assert_eq!(messages[3]["error"]["code"], -32002);
    assert_eq!(messages[4]["error"]["code"], -32600);
    assert_eq!(messages[5]["result"]["content"][0]["text"], "echo");
    assert_eq!(host.calls, 1);
}

#[test]
fn refresh_precedes_lookup_and_failed_reload_keeps_last_good_generation() {
    let mut host = Fixture {
        updates: [
            Ok(false),
            Ok(true),
            Err("private diagnostic".into()),
            Ok(false),
        ]
        .into(),
        ..Fixture::default()
    };
    let messages = exchange(
        &mut host,
        &[
            INITIALIZE,
            READY,
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/list"}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"echo"}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/list"}"#,
            r#"{"jsonrpc":"2.0","id":"改\n稿","method":"tools/call","params":{"name":"updated","arguments":{"text":"一\r\n二"}}}"#,
        ],
    );
    assert_eq!(messages.len(), 6);
    assert_eq!(messages[1]["result"]["tools"][0]["name"], "echo");
    assert_eq!(
        messages[2],
        json!({"jsonrpc":"2.0","method":"notifications/tools/list_changed"})
    );
    assert_eq!(messages[3]["error"]["code"], -32602);
    assert_eq!(messages[4]["result"]["tools"][0]["name"], "updated");
    assert_eq!(messages[5]["id"], "改\n稿");
    assert_eq!(
        messages[5]["result"],
        json!({"content":[{"type":"text","text":"一\r\n二"}],"isError":false})
    );
    assert!(host.updates.is_empty());
    assert_eq!(host.calls, 1);
}

#[test]
fn invalid_arguments_are_tool_errors_and_invalid_methods_are_protocol_errors() {
    let mut host = Fixture::default();
    let messages = exchange(
        &mut host,
        &[
            INITIALIZE,
            READY,
            r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"echo","arguments":[]}}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"echo","arguments":{"text":42}}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"tools/unknown"}"#,
        ],
    );
    assert_eq!(messages.len(), 4);
    assert_eq!(messages[1]["result"]["isError"], true);
    assert_eq!(messages[2]["result"]["isError"], true);
    assert_eq!(
        messages[2]["result"]["content"][0]["text"],
        "text must be a string"
    );
    assert_eq!(messages[3]["error"]["code"], -32601);
    assert_eq!(host.calls, 1);
}

#[test]
fn malformed_messages_and_oversize_lines_cannot_execute_or_consume_the_next_line() {
    let mut host = Fixture::default();
    let oversized = " ".repeat(MAX_BYTES + 2)
        + r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"echo"}}"#;
    let messages = exchange(
        &mut host,
        &[
            INITIALIZE,
            READY,
            r#"{"jsonrpc":"2.0","id":null,"method":"tools/call","params":{"name":"echo"}}"#,
            r#"{"jsonrpc":"2.0","id":1.5,"method":"tools/call","params":{"name":"echo"}}"#,
            "{",
            "[]",
            &oversized,
            r#"{"jsonrpc":"2.0","id":-2,"method":"ping"}"#,
        ],
    );
    assert_eq!(messages.len(), 7);
    for (message, code) in messages[1..6]
        .iter()
        .zip([-32600, -32600, -32700, -32600, -32600])
    {
        assert_eq!(message["error"]["code"], code);
        assert_eq!(message.get("id"), Some(&Value::Null));
    }
    assert_eq!(messages[6], json!({"jsonrpc":"2.0","id":-2,"result":{}}));
    assert_eq!(host.calls, 0);
}

#[test]
fn a_response_is_ignored_and_cannot_double_as_a_request() {
    let mut host = Fixture::default();
    let messages = exchange(
        &mut host,
        &[
            INITIALIZE,
            READY,
            r#"{"jsonrpc":"2.0","id":"answer","result":{}}"#,
            r#"{"jsonrpc":"2.0","id":"mixed","result":{},"method":"tools/call","params":{"name":"echo"}}"#,
        ],
    );
    assert_eq!(messages.len(), 2);
    assert_eq!(messages[1]["error"]["code"], -32600);
    assert_eq!(messages[1]["id"], "mixed");
    assert_eq!(host.calls, 0);
}
