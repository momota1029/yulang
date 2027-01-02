//! The editor supplies the base script. A submission includes all pending
//! lines, so abandoning an incomplete entry requires no call into Wasm.
use super::{PREVIEW_DEPTH, runtime_error};
use serde::Serialize;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::wasm_bindgen;
use yu_core::repl::{Error, Reply, Session, continuation_indent};

#[derive(Default)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct Repl {
    base: String,
    session: Session,
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Repl {
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(constructor))]
    pub fn new() -> Self {
        Self::default()
    }

    /// Only color the submitted command. The editor buffer may be a
    /// large program, and highlighting must never run it a second time.
    pub fn highlight(&self, input: &str) -> String {
        let lib = yu_core::effect::nominal::syntax::Prelude::standard().expect("standard prelude");
        let analysis = lib.analyze("repl.yu".as_ref(), input.into(), Some(&Default::default()));
        serde_json::to_string(&analysis.files[0].tokens).unwrap()
    }

    pub fn submit(&mut self, source: &str, input: &str) -> String {
        let editor_error = self.load_editor(source);
        let reply = match self.session.submit(input, PREVIEW_DEPTH) {
            Ok(Reply::More) => Response::More(continuation_indent(input)),
            Ok(Reply::Done { text, warnings }) => Response::Done(warnings + &text),
            Err(error) => Response::Error(describe(error)),
        };
        serde_json::to_string(&Submission {
            editor_error,
            reply,
        })
        .expect("serializable REPL result")
    }
}

impl Repl {
    // Bind the session to this revision even if the editor failed. Its
    // diagnostic belongs to the editor, and subsequent commands must keep
    // the definitions they added to the initially empty session.
    fn load_editor(&mut self, source: &str) -> Option<String> {
        if self.base == source {
            return None;
        }
        self.base = source.to_owned();
        self.session = Session::default();
        match Session::from_source(source, PREVIEW_DEPTH) {
            Ok(session) => {
                self.session = session;
                None
            }
            Err(error) => Some(describe(error)),
        }
    }
}

fn describe(error: Error) -> String {
    match error {
        Error::Runtime(error) => runtime_error(error),
        Error::Message(message) => message,
    }
}

#[derive(Serialize)]
struct Submission {
    #[serde(rename = "editorError", skip_serializing_if = "Option::is_none")]
    editor_error: Option<String>,
    #[serde(flatten)]
    reply: Response,
}

#[derive(Serialize)]
#[serde(tag = "kind", content = "text", rename_all = "lowercase")]
enum Response {
    More(String),
    Done(String),
    Error(String),
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    fn submit(repl: &mut Repl, source: &str, input: &str) -> Value {
        serde_json::from_str(&repl.submit(source, input)).unwrap()
    }

    fn done(text: &str) -> Value {
        json!({"kind": "done", "text": text})
    }

    #[test]
    fn editor_imports_and_private_bindings_are_available_without_repeating_results() {
        let mut repl = Repl::new();
        let source = "use std::data::list::first as get\nmy xs = [41,42]\nsay 7\nxs";
        assert_eq!(submit(&mut repl, source, "get xs"), done("opt::just 41\n"));
        assert_eq!(submit(&mut repl, source, "my second = 42"), done(""));
        assert_eq!(submit(&mut repl, source, ":t second"), done("int\n"));
        assert_eq!(submit(&mut repl, source, ":type say second"), done("()\n"));
        assert_eq!(submit(&mut repl, source, "say second"), done("42\n"));
        assert_eq!(submit(&mut repl, source, "second"), done("42\n"));
    }

    #[test]
    fn failed_submissions_preserve_history_but_even_a_broken_edit_discards_it() {
        let mut repl = Repl::new();
        let source = "my n = 42";
        assert_eq!(submit(&mut repl, source, "my x = n"), done(""));
        for input in ["my x = absent", "std::time::clock::now()"] {
            let result = submit(&mut repl, source, input);
            assert_eq!(result["kind"], "error", "{result}");
            assert_eq!(submit(&mut repl, source, "x"), done("42\n"));
        }
        let broken = submit(&mut repl, "my n =", "42");
        assert!(broken["editorError"].is_string());
        assert_eq!(broken["kind"], "done");
        assert_eq!(broken["text"], "42\n");
        assert_eq!(submit(&mut repl, "my n =", "x")["kind"], "error");
        assert_eq!(submit(&mut repl, source, "x")["kind"], "error");
        assert_eq!(submit(&mut repl, "my n = 7", "n"), done("7\n"));
        assert_eq!(submit(&mut repl, "", "n")["kind"], "error");
    }

    #[test]
    fn editor_errors_do_not_consume_commands_or_reset_the_new_session() {
        for source in ["my bad: int = true", "std::time::clock::now()"] {
            let mut repl = Repl::new();
            let mut first = submit(&mut repl, source, "1");
            let error = first
                .as_object_mut()
                .unwrap()
                .remove("editorError")
                .unwrap();
            assert!(!error.as_str().unwrap().is_empty());
            assert_eq!(first, done("1\n"));
            assert_eq!(submit(&mut repl, source, "my x = 21"), done(""));
            assert_eq!(submit(&mut repl, source, "x * 2"), done("42\n"));
            assert_eq!(submit(&mut repl, "my n = 3", "n"), done("3\n"));
            assert_eq!(submit(&mut repl, "my n = 3", "x")["kind"], "error");
        }
    }

    #[test]
    fn string_range_reads_in_the_repl() {
        let mut repl = Repl::new();
        assert_eq!(submit(&mut repl, "", r#""yuami"[1..]"#), done("\"uami\"\n"));
        assert_eq!(submit(&mut repl, "", r#""湯浴み"[4..]"#), done("\"\"\n"));
    }

    #[test]
    fn incomplete_input_can_be_replaced_and_the_matching_brace_submits() {
        let mut repl = Repl::new();
        for (input, indent) in [
            ("my f x =", "    "),
            ("my f x = // body", "    "),
            ("my f x =\n    x + x", "    "),
            ("my f x =\n    if x > 0:", "        "),
            ("my f x =\n    if x > 0:\n        x\n    else:", "        "),
            ("say:", "    "),
            ("for x in 1..2:", "    "),
            ("{", ""),
            ("{\n    my s = \"}\"\n", ""),
            ("{\n    { 1 }\n// }", ""),
            ("{\n    say \"a:\" // =", "    "),
            ("{\n    my s = \"\"\"\n    text:", "    "),
            ("{\n    x ==", "    "),
            ("{\n    x !=", "    "),
        ] {
            assert_eq!(
                submit(&mut repl, "", input),
                json!({"kind": "more", "text": indent}),
                "{input}"
            );
        }
        assert_eq!(submit(&mut repl, "", "my f x =\n    x + x\n"), done(""));
        assert_eq!(
            submit(&mut repl, "", "{\n    my n = 21\n    f n\n}"),
            done("42\n")
        );
        assert_eq!(submit(&mut repl, "", "n")["kind"], "error");
        assert_eq!(submit(&mut repl, "", "my broken =\n")["kind"], "error");
    }

    #[test]
    fn explicit_groups_preserve_session_bindings_and_interleaved_output() {
        let mut repl = Repl::new();
        let input = ":{\nmy n = 21\n{ n }\n\nsay n\nn + n";
        assert_eq!(submit(&mut repl, "", input)["kind"], "more");
        assert_eq!(
            submit(&mut repl, "", &format!("{input}\n:}}")),
            done("21\n21\n42\n")
        );
        assert_eq!(submit(&mut repl, "", "n"), done("21\n"));
    }

    #[test]
    fn a_changed_editor_write_cannot_publish_its_suffix() {
        let mut repl = Repl::new();
        let source = "say 1";
        let changed = submit(
            &mut repl,
            source,
            r#"my say x = std::io::console::out::write "1\nextra\n""#,
        );
        assert_eq!(changed["kind"], "error");
        assert!(
            changed["text"]
                .as_str()
                .unwrap()
                .contains("changes earlier results")
        );
        assert_eq!(submit(&mut repl, source, "say 2"), done("2\n"));
    }

    #[test]
    fn new_warnings_precede_the_reply_and_are_not_replayed() {
        let mut repl = Repl::new();
        let source = "struct user_id {raw:int}\ncast(x:user_id): int = x.raw\nmy c = false";
        let group = ":{\nmy x = if c: 1 else: user_id {raw:7}\nmy n:int = x\nmy y = x\nn.say\n:}";
        assert_eq!(
            submit(&mut repl, source, group),
            done("warning: `y` can be int or user_id, and no use expects one of them\n7\n")
        );
        assert_eq!(submit(&mut repl, source, "n"), done("7\n"));
    }
}
