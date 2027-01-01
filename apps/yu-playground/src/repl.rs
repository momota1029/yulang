//! The editor supplies the base script. A submission includes all pending
//! lines, so abandoning an incomplete entry requires no call into Wasm.
use super::{PREVIEW_DEPTH, runtime_error};
use serde::Serialize;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::wasm_bindgen;
use yu_core::repl::{Error, Reply, Session};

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
        let response = match self.evaluate(source, input) {
            Ok(Reply::More) => Response::More(String::new()),
            Ok(Reply::Done { text, warnings }) => Response::Done(warnings + &text),
            Err(Error::Runtime(error)) => Response::Error(runtime_error(error)),
            Err(Error::Message(message)) => Response::Error(message),
        };
        serde_json::to_string(&response).expect("serializable REPL result")
    }
}

impl Repl {
    fn evaluate(&mut self, source: &str, input: &str) -> Result<Reply, Error> {
        if self.base != source {
            // An invalid edit must also discard the previous conversation.
            *self = Self::default();
            self.session = Session::from_source(source, PREVIEW_DEPTH)?;
            self.base = source.to_owned();
        }
        self.session.submit(input, PREVIEW_DEPTH)
    }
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
        assert_eq!(submit(&mut repl, "my n =", "42")["kind"], "error");
        assert_eq!(submit(&mut repl, source, "x")["kind"], "error");
        assert_eq!(submit(&mut repl, "my n = 7", "n"), done("7\n"));
        assert_eq!(submit(&mut repl, "", "n")["kind"], "error");
    }

    #[test]
    fn incomplete_input_can_be_replaced_and_the_matching_brace_submits() {
        let mut repl = Repl::new();
        let more = json!({"kind": "more", "text": ""});
        for input in [
            "my f x =",
            "my f x =\n    x + x",
            "{",
            "{\n    my s = \"}\"\n",
            "{\n    { 1 }\n// }",
        ] {
            assert_eq!(submit(&mut repl, "", input), more, "{input}");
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
