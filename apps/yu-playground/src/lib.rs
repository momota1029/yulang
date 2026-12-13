//! One checked image per worker. The browser VM has no host inputs and
//! its only external output is captured here. Revisit replay before
//! exposing clocks, randomness, files or any other host effects.
use serde::Serialize;
use std::sync::Arc;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::wasm_bindgen;
use yu_core::effect::nominal::syntax::{
    Diagnostic, Prelude,
    script::{RunError, Script, Types},
};

#[derive(Default)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct Playground {
    last: Option<Prepared>,
}

struct Prepared {
    text: Arc<str>,
    script: Script,
    types: Types,
    success: Option<Success>,
}

struct Success {
    roots: Vec<String>,
    stdout: String,
}

impl Success {
    const MAX_BYTES: usize = 256 * 1024;

    fn fits(&self) -> bool {
        let storage = self.stdout.capacity() + self.roots.capacity() * size_of::<String>();
        storage <= Self::MAX_BYTES
            && self.roots.iter().map(String::capacity).sum::<usize>() <= Self::MAX_BYTES - storage
    }
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Playground {
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(constructor))]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn run(&mut self, source: &str) -> String {
        if let Some(image) = &self.last
            && let Some(answer) = &image.success
            && &*image.text == source
        {
            return Output {
                types: &image.types,
                cached: true,
                replayed: true,
                roots: &answer.roots,
                stdout: &answer.stdout,
                error: None,
            }
            .encode();
        }
        self.rerun(source)
    }

    /// Always execute in a new VM, even for an identical source.
    pub fn rerun(&mut self, source: &str) -> String {
        let out = self.evaluate(source);
        let wire = out.encode();
        if out.error.is_none() {
            let answer = Success {
                roots: out.roots,
                stdout: out.stdout,
            };
            self.last.as_mut().expect("checked image").success = answer.fits().then_some(answer);
        }
        wire
    }
}

impl Playground {
    fn prepare(&mut self, source: &str) -> Result<(&Prepared, bool), Diagnostic> {
        let cached = self
            .last
            .as_ref()
            .is_some_and(|image| &*image.text == source);
        if !cached {
            let text = Arc::<str>::from(source);
            let (script, types) = Prelude::standard()?.inspect_script(text.clone())?;
            self.last = Some(Prepared {
                text,
                script,
                types,
                success: None,
            });
        }
        let image = self.last.as_mut().expect("checked image");
        image.success = None;
        Ok((image, cached))
    }

    fn evaluate(&mut self, source: &str) -> Output<'_> {
        let (image, cached) = match self.prepare(source) {
            Ok(entry) => entry,
            Err(d) => {
                return Output {
                    error: Some(Problem {
                        message: format!("{:?}", d.cause),
                        start: Some(d.range.start),
                        end: Some(d.range.end),
                    }),
                    ..Output::default()
                };
            }
        };
        let mut bytes = Vec::new();
        let result = image.script.run(&mut bytes, 65_536);
        let stdout = String::from_utf8(bytes).expect("VM writes UTF-8");
        match result {
            Ok(roots) => Output {
                cached,
                replayed: false,
                stdout,
                roots,
                types: &image.types,
                error: None,
            },
            Err(e) => Output {
                cached,
                stdout,
                error: Some(Problem {
                    message: match e {
                        RunError::Io(e) => e.to_string(),
                        RunError::Abort(message) => message.to_string(),
                        RunError::Timeout => "call depth exceeded".into(),
                        RunError::InvalidImage => "invalid code image".into(),
                    },
                    start: None,
                    end: None,
                }),
                ..Output::default()
            },
        }
    }
}

#[derive(Default, Serialize)]
struct Output<'a, R = Vec<String>, S = String> {
    types: &'a [(String, Option<String>)],
    cached: bool,
    replayed: bool,
    roots: R,
    stdout: S,
    error: Option<Problem>,
}

impl<R: Serialize, S: Serialize> Output<'_, R, S> {
    fn encode(&self) -> String {
        serde_json::to_string(self).expect("serializable playground result")
    }
}

#[derive(Serialize)]
struct Problem {
    message: String,
    start: Option<usize>,
    end: Option<usize>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_only_successful_identical_inputs_and_allow_fresh_execution() {
        let decode = |json: String| serde_json::from_str::<serde_json::Value>(&json).unwrap();
        let mut p = Playground::new();
        let source = "our a = 42\nsay a\na";
        let mut expected = decode(p.run(source));
        assert_eq!(expected["cached"], false);
        assert_eq!(expected["replayed"], false);
        assert_eq!(expected["stdout"], "42\n");
        expected["cached"] = true.into();
        expected["replayed"] = true.into();
        assert_eq!(decode(p.run(source)), expected);
        expected["replayed"] = false.into();
        assert_eq!(decode(p.rerun(source)), expected);
        let invalid = decode(p.run("unknown_name"));
        assert!(invalid["error"].is_object());
        assert_eq!(invalid["stdout"], "");
        assert_eq!(invalid["replayed"], false);
        assert_eq!(decode(p.run("say 43"))["stdout"], "43\n");
        assert_eq!(decode(p.run(source))["cached"], false);
    }

    #[test]
    fn large_answers_do_not_stay_in_memory_for_replay() {
        let mut p = Playground::new();
        let source = format!("say \"{}\"", "a".repeat(Success::MAX_BYTES));
        for cached in [false, true] {
            let out: serde_json::Value = serde_json::from_str(&p.run(&source)).unwrap();
            assert_eq!(
                out["stdout"].as_str().unwrap().len(),
                Success::MAX_BYTES + 1
            );
            assert_eq!(out["cached"], cached);
            assert_eq!(out["replayed"], false);
        }
    }

    #[test]
    fn types_are_projections_of_the_checked_image() {
        let mut p = Playground::new();
        let src = include_str!("../../../examples/playground/types.yu");
        for cached in [false, true] {
            let out = p.evaluate(src);
            assert_eq!(out.cached, cached);
            assert_eq!(
                out.types,
                [
                    ("id".into(), Some("'a -> 'a".into())),
                    ("answer".into(), Some("int".into())),
                    ("name".into(), Some("str".into())),
                    ("pair".into(), Some("(int, str)".into())),
                ]
            );
        }
    }

    #[test]
    fn a_later_private_binding_cannot_change_the_reported_type() {
        let mut p = Playground::new();
        let out = p.evaluate("our id x = x\npub answer = id 42\nmy answer = true\nanswer");
        assert_eq!(out.roots, ["true"]);
        assert_eq!(
            out.types,
            [
                ("id".into(), Some("'a -> 'a".into())),
                ("answer".into(), Some("int".into())),
            ]
        );
    }

    #[test]
    fn reuse_code_but_start_with_fresh_state() {
        let mut engine = Playground::new();
        let src = include_str!("../../../examples/playground/list-update.yu");
        for cached in [false, true] {
            let out = engine.evaluate(src);
            assert_eq!(out.cached, cached);
            assert!(out.error.is_none());
            assert_eq!(out.stdout, "[2, 6, 4]\n");
        }
        let out = engine.evaluate("6 * 7");
        assert!(!out.cached);
        assert_eq!(out.roots, ["42"]);
    }

    #[test]
    fn invalid_edits_cannot_execute_a_previous_image() {
        let mut engine = Playground::new();
        assert_eq!(engine.evaluate("say 42").stdout, "42\n");
        let src = "// 編集\nunknown_name";
        let out = engine.evaluate(src);
        assert!(out.stdout.is_empty() && out.roots.is_empty());
        let error = out.error.unwrap();
        assert_eq!(
            &src[error.start.unwrap()..error.end.unwrap()],
            "unknown_name"
        );
        assert_eq!(engine.evaluate("say 43").stdout, "43\n");
    }
}
