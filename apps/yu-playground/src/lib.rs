//! The browser worker owns one checked image. Reusing it never reuses
//! runtime slots, captured continuations, output or mutable references.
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
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Playground {
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(constructor))]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn run(&mut self, source: &str) -> String {
        serde_json::to_string(&self.evaluate(source)).expect("serializable playground result")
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
            });
        }
        Ok((self.last.as_ref().expect("checked image"), cached))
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
struct Output<'a> {
    types: &'a [(String, Option<String>)],
    cached: bool,
    roots: Vec<String>,
    stdout: String,
    error: Option<Problem>,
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
