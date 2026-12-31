//! One checked image per worker. The browser VM has no host inputs and
//! its only external output is captured here. Revisit replay before
//! exposing clocks, randomness, files or any other host effects.
use serde::Serialize;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::wasm_bindgen;
use yu_core::effect::nominal::syntax::{
    Diagnostic,
    script::{EditError, Host, Incremental, RunError, Script, Types},
};

mod repl;
pub use repl::Repl;

const PREVIEW_DEPTH: usize = 65_536;

#[derive(Default)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct Playground {
    last: Option<Prepared>,
    inference: Incremental,
}

struct Prepared {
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

    /// Analysis never advances the execution or replay revision.
    pub fn analyze(&self, source: &str) -> String {
        let lib = yu_core::effect::nominal::syntax::Prelude::standard().expect("standard prelude");
        let result = lib.analyze("main.yu".as_ref(), source.into(), Some(&Default::default()));
        serde_json::to_string(&result).unwrap()
    }

    /// Complete a module member, typed selection, or document command
    /// without opening host files or running the program.
    pub fn members(&self, source: &str, start: usize) -> String {
        let lib = yu_core::effect::nominal::syntax::Prelude::standard().expect("standard prelude");
        if source.get(..start).is_some_and(|s| s.ends_with('.')) {
            let main = std::path::Path::new("main.yu");
            let methods =
                lib.editor_methods(main, main, source, Some(&Default::default()), start, "");
            return serde_json::to_string(&methods).unwrap();
        }
        let result =
            lib.editor_members("main.yu".as_ref(), source, Some(&Default::default()), start);
        serde_json::to_string(&result).unwrap()
    }

    pub fn run(&mut self, source: &str) -> String {
        if let Some(image) = &self.last
            && let Some(answer) = &image.success
            && self.inference.matches_source(source)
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
        let (wire, success) = out.finish();
        self.remember(success);
        wire
    }

    /// Replace UTF-8 bytes in the last successfully compiled source and
    /// execute in a fresh VM. A runtime failure still commits the edit.
    pub fn run_edit(&mut self, start: usize, end: usize, insert: &str) -> String {
        let (script, types) = match self.inference.inspect_edit(start..end, insert) {
            Ok(pair) => pair,
            Err(error) => {
                let problem = match error {
                    EditError::Compile(d) => Problem::from(d),
                    e => Problem {
                        message: format!("{e:?}"),
                        hint: None,
                        start: None,
                        end: None,
                        related: Vec::new(),
                    },
                };
                return Output::problem(problem).encode();
            }
        };
        let image = self.last.insert(Prepared {
            script,
            types,
            success: None,
        });
        let (wire, success) = Self::execute(image, false).finish();
        self.remember(success);
        wire
    }
}

impl Playground {
    fn remember(&mut self, success: Option<Success>) {
        if let Some(answer) = success {
            self.last.as_mut().expect("checked image").success = answer.fits().then_some(answer);
        }
    }

    fn prepare(&mut self, source: &str) -> Result<(&Prepared, bool), Diagnostic> {
        let cached = self.inference.matches_source(source);
        if !cached {
            let (script, types) = self.inference.inspect_script(source.into())?;
            self.last = Some(Prepared {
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
        match self.prepare(source) {
            Ok((image, cached)) => Self::execute(image, cached),
            Err(d) => Output::problem(d.into()),
        }
    }

    fn execute(image: &Prepared, cached: bool) -> Output<'_> {
        let mut bytes = Vec::new();
        let result = image
            .script
            .run_with_host(&mut bytes, PREVIEW_DEPTH, Host::Preview);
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
                    hint: None,
                    message: runtime_error(e),
                    start: None,
                    end: None,
                    related: Vec::new(),
                }),
                ..Output::default()
            },
        }
    }
}

fn runtime_error(e: RunError) -> String {
    match e {
        RunError::Io(e) => e.to_string(),
        RunError::Abort(message) => message.to_string(),
        RunError::Timeout => "call depth exceeded".into(),
        RunError::InvalidImage => "invalid code image".into(),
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

impl Output<'_> {
    fn problem(problem: Problem) -> Self {
        Self {
            error: Some(problem),
            ..Self::default()
        }
    }

    fn finish(self) -> (String, Option<Success>) {
        let wire = self.encode();
        let answer = self.error.is_none().then_some(Success {
            roots: self.roots,
            stdout: self.stdout,
        });
        (wire, answer)
    }
}

impl<R: Serialize, S: Serialize> Output<'_, R, S> {
    fn encode(&self) -> String {
        serde_json::to_string(self).expect("serializable playground result")
    }
}

#[derive(Serialize)]
struct Problem {
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    hint: Option<String>,
    start: Option<usize>,
    end: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    related: Vec<Related>,
}

#[derive(Serialize)]
struct Related {
    message: String,
    origin: String,
    role: &'static str,
    ty: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    source: Option<String>,
    start: usize,
    end: usize,
}

impl From<Diagnostic> for Problem {
    fn from(diagnostic: Diagnostic) -> Self {
        let hint = diagnostic.unsupported_hint();
        let message = diagnostic.summary();
        let mut related = Vec::new();
        if let Some(origins) = diagnostic.origins {
            let pair = [("expected", origins.expected), ("actual", origins.actual)];
            for (role, item) in pair
                .into_iter()
                .chain(origins.callee.map(|s| ("callee", s)))
            {
                // Keep Y2's origin codes and English wire messages. The UI
                // can translate them using role and ty without parsing prose.
                let kind = item.kind.as_str();
                related.push(Related {
                    message: if role == "callee" {
                        format!(
                            "this callee requires an argument compatible with `{}`",
                            item.ty
                        )
                    } else {
                        format!(
                            "{role} type comes from this {}: {}",
                            kind.replace('-', " "),
                            item.ty
                        )
                    },
                    origin: kind.replace('-', "_"),
                    role,
                    ty: item.ty,
                    source: item.source.map(|path| path.display().to_string()),
                    start: item.range.start,
                    end: item.range.end,
                });
            }
        }
        Self {
            message,
            hint,
            start: Some(diagnostic.range.start),
            end: Some(diagnostic.range.end),
            related,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_list_rest_annotation_checks_the_invariant_element_type() {
        let mut engine = Playground::new();
        let source = "pub f(xs:list int)=case xs: [..rs:list int]->rs\nsay: f [3,4]";
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(initial.stdout, "[3, 4]\n");
        let types = initial.types.to_vec();
        let bad = "pub f(xs:list int)=case xs: [..rs:list float]->rs\nsay 3";
        let invalid = engine.evaluate(bad);
        assert!(invalid.stdout.is_empty() && invalid.roots.is_empty());
        assert_eq!(invalid.error.unwrap().message, "InconsistentTypes");
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, "[3, 4]\n");
        assert_eq!(repaired.types, types);
    }

    #[test]
    fn display_hint_tracks_the_edited_type_and_clears_on_repair() {
        let mut p = Playground::new();
        let src = "struct point {x:int,y:int}\nmy p = point {x:1,y:2}\nsay p";
        let bad: serde_json::Value = serde_json::from_str(&p.run(src)).unwrap();
        let error = &bad["error"];
        assert_eq!(error["message"], "Unsupported(FieldTail)");
        assert_eq!(error["start"], src.len() - 1);
        assert_eq!(error["end"], src.len());
        assert!(
            error["hint"]
                .as_str()
                .unwrap()
                .contains("impl Display point")
        );
        let fixed: serde_json::Value = serde_json::from_str(&p.run(&format!("{src}.x"))).unwrap();
        assert!(fixed["error"].is_null());
        assert_eq!(fixed["stdout"], "1\n");
    }

    #[test]
    fn preview_denies_native_io_even_when_built_for_the_desktop() {
        let mut p = Playground::new();
        for source in [
            "my l = net::listen 0\nsay l.port",
            "my l = net::listen 42\nsay l.port",
        ] {
            let out: serde_json::Value = serde_json::from_str(&p.run(source)).unwrap();
            let message = out["error"]["message"].as_str().unwrap();
            assert!(
                message.contains("yulang.unsupported-host-capability"),
                "{message}"
            );
            assert!(message.contains("std::io::net::net"), "{message}");
        }
    }

    #[test]
    fn mismatch_reports_both_type_origins_as_utf8_ranges() {
        let mut p = Playground::new();
        let prefix = "// 編集 🦋\n";
        let source = format!("{prefix}my x: int = true");
        let out: serde_json::Value = serde_json::from_str(&p.run(&source)).unwrap();
        let error = &out["error"];
        assert_eq!(error["message"], "InconsistentTypes");
        assert_eq!(
            error["related"],
            serde_json::json!([
                {
                    "role": "expected",
                    "origin": "type_annotation",
                    "ty": "int",
                    "message": "expected type comes from this type annotation: int",
                    "start": prefix.len() + 6,
                    "end": prefix.len() + 9,
                },
                {
                    "role": "actual",
                    "origin": "expression",
                    "ty": "bool",
                    "message": "actual type comes from this expression: bool",
                    "start": prefix.len() + 12,
                    "end": prefix.len() + 16,
                }
            ])
        );
        for source in ["unknown_name", "1 / 0"] {
            let out: serde_json::Value = serde_json::from_str(&p.run(source)).unwrap();
            assert!(out["error"].is_object());
            assert!(out["error"].get("related").is_none());
        }
    }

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
    fn edited_body_can_reuse_a_callers_type_without_replaying_the_answer() {
        let mut p = Playground::new();
        let source = "our leaf x = 1\nour use_leaf x = leaf x\nsay (use_leaf 0)";
        let first = p.run(source);
        let result: serde_json::Value = serde_json::from_str(&first).unwrap();
        assert_eq!(result["stdout"], "1\n");
        let changed = p.run(&source.replace(" = 1", " = 2"));
        let output: serde_json::Value = serde_json::from_str(&changed).unwrap();
        assert_eq!(output["types"], result["types"]);
        assert_eq!(output["stdout"], "2\n");
        assert_eq!(output["cached"], false);
        assert_eq!(output["replayed"], false);
        assert_eq!(p.inference.stats().reused, 1);
    }

    #[test]
    fn range_runs_use_the_last_checked_utf8_source() {
        let mut p = Playground::new();
        let decode = |json: String| serde_json::from_str::<serde_json::Value>(&json).unwrap();
        assert_eq!(
            decode(p.run_edit(0, 0, ""))["error"]["message"],
            "NoSnapshot"
        );
        let s = "say \"あ\"\n1 / 1";
        p.run(s);
        assert_eq!(
            decode(p.run_edit(6, 7, ""))["error"]["message"],
            "InvalidRange"
        );
        let changed = decode(p.run_edit(5, 8, "文字"));
        assert_eq!(changed["stdout"], "文字\n");
        assert_eq!(changed["replayed"], false);
        assert!(p.inference.stats().reused_syntax);
        let src = s.replace("あ", "文字");
        assert_eq!(decode(p.run(&src))["replayed"], true);
        assert!(decode(p.run_edit(5, 11, "%{missing}"))["error"].is_object());
        assert_eq!(decode(p.run(&src))["replayed"], true);
        let end = src.len();
        let failed = decode(p.run_edit(end - 1, end, "0"));
        assert!(failed["error"].is_object());
        assert_eq!(decode(p.run(&src.replace("/ 1", "/ 0")))["replayed"], false);
        let fixed = decode(p.run_edit(end - 1, end, "2"));
        assert_eq!(fixed["stdout"], "文字\n");
        assert_eq!(fixed["error"], serde_json::Value::Null);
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
    fn a_named_reference_import_is_checked_after_an_edit() {
        let mut playground = Playground::new();
        let source = r#"use std::prelude::{ref as rtype}
pub read(r: rtype 'e int) = r.get()
read (rtype {run: \f -> {f 7; ()}})"#;
        let good = playground.evaluate(source);
        assert!(good.error.is_none());
        assert_eq!(good.roots, ["7"]);
        let start = source.find("f 7").unwrap() + 2;
        let bad: serde_json::Value =
            serde_json::from_str(&playground.run_edit(start, start + 1, r#""wrong""#)).unwrap();
        assert_eq!(bad["error"]["message"], "InconsistentTypes");
    }

    #[test]
    fn an_unused_bottom_result_is_checked_after_an_edit() {
        let mut playground = Playground::new();
        let source = "pub f(): never = builtin::abort \"stop\"\nsay 3";
        let good = playground.evaluate(source);
        assert!(good.error.is_none());
        assert_eq!(good.stdout, "3\n");
        assert_eq!(good.types, [("f".into(), Some("() -> never".into()))]);
        let body = "builtin::abort \"stop\"";
        let start = source.find(body).unwrap();
        let bad = playground.evaluate("pub f(): never = 7\nsay 3");
        assert!(bad.error.is_some());
        assert_eq!(bad.stdout, "");
        // Re-open the good revision before applying the incremental edit.
        assert!(playground.evaluate(source).error.is_none());
        let changed: serde_json::Value =
            serde_json::from_str(&playground.run_edit(start, start + body.len(), "7")).unwrap();
        assert!(changed["error"].is_object());
        assert_eq!(changed["stdout"], "");
    }

    #[test]
    fn bottom_result_does_not_accept_a_returned_lambda() {
        let mut p = Playground::new();
        let src = "pub f(): never = builtin::abort \"stop\"\nsay 3";
        assert!(p.evaluate(src).error.is_none());
        let start = src.find("builtin").unwrap();
        let edit: serde_json::Value =
            serde_json::from_str(&p.run_edit(start, start, r"\x -> ")).unwrap();
        assert!(edit["error"].is_object());
        assert_eq!(edit["stdout"], "");
    }

    #[test]
    fn scalar_result_rejects_an_unsaturated_named_function() {
        let mut p = Playground::new();
        let source = "pub keep x y = y\npub f(): int = keep 1 3\nsay: f()";
        let good = p.evaluate(source);
        assert!(good.error.is_none());
        assert_eq!(good.stdout, "3\n");
        let start = source.find(" 3").unwrap();
        let edit: serde_json::Value =
            serde_json::from_str(&p.run_edit(start, start + 2, "")).unwrap();
        assert!(edit["error"].is_object());
        assert_eq!(edit["stdout"], "");
    }

    #[test]
    fn scalar_result_rejects_a_lambda_after_an_edit() {
        let mut p = Playground::new();
        let source = "pub f(): int = 7\nsay 3";
        let good = p.evaluate(source);
        assert!(good.error.is_none());
        assert_eq!(good.stdout, "3\n");
        let start = source.find('7').unwrap();
        let edit: serde_json::Value =
            serde_json::from_str(&p.run_edit(start, start + 1, r#"\x -> x"#)).unwrap();
        assert!(edit["error"].is_object());
        assert_eq!(edit["stdout"], "");
    }

    #[test]
    fn a_private_import_stays_out_of_types_across_visibility_edits() {
        let mut p = Playground::new();
        let src = "use std::stats::numeric::square as sq\nmy calc x=sq x\nsay: calc 3.0";
        let start = src.find("my calc").unwrap();
        let initial: serde_json::Value = serde_json::from_str(&p.run(src)).unwrap();
        assert_eq!(initial["stdout"], "9.0\n");
        assert_eq!(initial["types"], serde_json::json!([]));
        let edited: serde_json::Value =
            serde_json::from_str(&p.run_edit(start, start + 2, "our")).unwrap();
        assert_eq!(edited["stdout"], initial["stdout"]);
        assert_eq!(
            edited["types"],
            serde_json::json!([["calc", "float -> float"]])
        );
        let restored: serde_json::Value =
            serde_json::from_str(&p.run_edit(start, start + 3, "my")).unwrap();
        assert_eq!(restored["stdout"], initial["stdout"]);
        assert_eq!(restored["types"], initial["types"]);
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
    fn editing_a_captured_list_updates_the_public_reader_type() {
        let mut p = Playground::new();
        let source = "our first (xs:list int) = {my at i=xs[i]; at 0}";
        let decode = |json: String| serde_json::from_str::<serde_json::Value>(&json).unwrap();
        let original = decode(p.run(source));
        assert_eq!(
            original["types"],
            serde_json::json!([["first", "list int -> int"]])
        );
        let start = source.find("int").unwrap();
        let edited = decode(p.run_edit(start, start + 3, "str"));
        assert_eq!(
            edited["types"],
            serde_json::json!([["first", "list str -> str"]])
        );
        let restored = decode(p.run_edit(start, start + 3, "int"));
        assert_eq!(restored["types"], original["types"]);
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
    fn written_scalar_formals_check_unused_bodies_and_preserve_empty_domains() {
        let mut engine = Playground::new();
        for source in ["our f(0:int) = 7\nsay 3", "our f = \\(0:int) -> 7\nsay 3"] {
            let out = engine.evaluate(source);
            assert!(out.stdout.is_empty() && out.roots.is_empty());
            let error = out.error.unwrap();
            assert_eq!(error.message, "RefutableParameter");
            assert_eq!(&source[error.start.unwrap()..error.end.unwrap()], "0");
            let good = engine.evaluate(&source.replace("0:int", "0:never"));
            assert!(good.error.is_none(), "{}", good.encode());
            assert_eq!(good.stdout, "3\n");
        }
    }

    #[test]
    fn resolved_scalar_aliases_and_finite_literal_formals_do_not_execute() {
        let cases: Vec<(String, String)> = serde_json::from_str(include_str!(
            "../../../crates/yu-core/tests/fixtures/written-scalar-formals.json"
        ))
        .unwrap();
        let mut engine = Playground::new();
        for (source, leaf) in cases {
            let out = engine.evaluate(&source);
            assert!(out.stdout.is_empty() && out.roots.is_empty(), "{source}");
            let error = out.error.expect(&source);
            assert_eq!(error.message, "RefutableParameter", "{source}");
            assert_eq!(&source[error.start.unwrap()..error.end.unwrap()], leaf);
        }
        let good = engine.evaluate("type scalar = int\nour f(x:scalar)=x\nsay: f 7");
        assert!(good.error.is_none(), "{}", good.encode());
        assert_eq!(good.stdout, "7\n");
    }

    #[test]
    fn nested_structural_tag_leaf_coverage_survives_edits() {
        let source = include_str!("../../../crates/yu-core/tests/fixtures/nested-tag-case.yu");
        let mut engine = Playground::new();
        let good = engine.evaluate(source);
        assert!(good.error.is_none(), "{}", good.encode());
        assert_eq!(
            good.stdout,
            "31\n11\n31\n(1, 2)\n7\n()\n8\n41\n42\n7\n7\n[3, 4]\n5\n()\n9\n"
        );
        let expected = good.stdout.to_string();
        let invalid = source.replace(
            ":outer (:inner false) -> 2\n    _ -> {say 99; 3}",
            ":outer (:inner false) if true -> 2",
        );
        assert_ne!(source, invalid);
        let bad = engine.evaluate(&invalid);
        assert!(
            bad.error.is_some() && bad.stdout.is_empty(),
            "{}",
            bad.encode()
        );
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, expected);
    }

    #[test]
    fn unused_inline_ascription_names_are_checked_before_execution() {
        let mut engine = Playground::new();
        for body in [
            "our p()={my unused=(1 as ((missing_type)));2}",
            "our p()=(1 as missing_type int)",
            "our p()=([] as list (missing_type int))",
            "our p()=(1, 2) as (int, missing_type int)",
            "our f(x:missing_type int)=7",
            "our f(x):missing_type int=x",
            "our f(x:list (missing_type int))=7",
            "our p()=(1, 2) as (int, missing_type)",
            "our p()=({x:1,y:2,} as {x:int,y:missing_type})",
            "our p()=((1, 2), 3) as ((int, missing_type), int)",
            "our p()=[] as list (int, missing_type)",
            "our p()=({x:1,y:[2],} as {x:int,y:list missing_type})",
            "our p()=({x:1,} as {x?:int,x:missing_type})",
        ] {
            let source = format!("// 型 🦋\n{body}\nsay 3");
            let out = engine.evaluate(&source);
            assert!(out.stdout.is_empty() && out.roots.is_empty(), "{source}");
            let error = out.error.unwrap();
            assert_eq!(
                &source[error.start.unwrap()..error.end.unwrap()],
                "missing_type"
            );
            assert_eq!(error.message, "Unknown(\"missing_type\")");
        }
        let good = engine.evaluate("our p()=(41 as int)+1\nsay: p()");
        assert!(good.error.is_none(), "{}", good.encode());
        assert_eq!(good.stdout, "42\n");
    }

    #[test]
    fn unused_qualified_inline_heads_are_checked_before_execution() {
        let mut engine = Playground::new();
        for (body, name, spelling) in [
            (
                "our p(x)=x as std::text::regex::captures int",
                "captures",
                "::captures",
            ),
            (
                "our p(x)=x as std::text::regex::absent int",
                "absent",
                "::absent",
            ),
            (
                "our p(x:std::text::regex::captures int)=x",
                "captures",
                "::captures",
            ),
            (
                "our p(x)=x as (int,std::text::regex::captures)",
                "captures",
                "::captures",
            ),
            (
                "our p(x)=x as std::text::path::of_bytes int",
                "of_bytes",
                "::of_bytes",
            ),
            (
                "our p(x)=x as std::text::path::absent int",
                "absent",
                "::absent",
            ),
            ("our p(x)=x as (int,absent::item)", "absent", "absent::item"),
            ("our p(x)=x as {a:absent::item}", "absent", "absent::item"),
            (
                "our p(x)=x as {a?:int,a:absent::item}",
                "absent",
                "absent::item",
            ),
            (
                "our p(x)=x as list (int,absent::item)",
                "absent",
                "absent::item",
            ),
            (
                "our p(x)=x as (int,std::control::var::absent)",
                "absent",
                "::absent",
            ),
            (
                "our p(x)=x as (int,std::data::list::absent)",
                "absent",
                "::absent",
            ),
            (
                "our p()=(1 as absent::item int)",
                "absent",
                "absent::item int",
            ),
            (
                "our p(x)=x as absent::ref _ int",
                "absent",
                "absent::ref _ int",
            ),
            (
                "our p()=([] as list (absent::item int))",
                "absent",
                "absent::item int",
            ),
            (
                "our p()=(1,2) as (int,absent::item int)",
                "absent",
                "absent::item int",
            ),
            (
                "our p()=({x:1,} as {x:absent::item int})",
                "absent",
                "absent::item int",
            ),
            (
                "our p()=({x:1,} as {x?:int,x:absent::item int})",
                "absent",
                "absent::item int",
            ),
            (
                "our p()=({x:1,} as {x:int,x:absent::item})",
                "absent",
                "absent::item",
            ),
            (
                "our p()=({x:1,} as {x:int,x:absent::item int})",
                "absent",
                "absent::item int",
            ),
            (
                "our p(x)=x as std::control::var::absent int",
                "absent",
                "::absent",
            ),
            (
                "our p(x)=x as std::data::list::absent int",
                "absent",
                "::absent",
            ),
        ] {
            let source = format!("// 型 🦋\n{body}\nsay 3");
            let out = engine.evaluate(&source);
            assert!(out.stdout.is_empty() && out.roots.is_empty(), "{source}");
            let error = out.error.unwrap();
            assert_eq!(
                source[error.start.unwrap()..error.end.unwrap()].trim(),
                spelling
            );
            assert_eq!(error.message, format!("Unknown(\"{name}\")"));
        }
        for (body, finish, expected) in [
            (
                "mod owner:\n    pub type scalar=int\nour p()=(1,2) as (int,owner::scalar)",
                "say 3",
                "3\n",
            ),
            (
                "mod std:\n    pub mod control:\n        pub mod var:\n            pub type scalar=int\nour p(x)=x as (int,std::control::var::scalar)",
                "say 3",
                "3\n",
            ),
            (
                "our p()=[] as std::data::list::list int",
                "say: p()",
                "[]\n",
            ),
            ("our p(x)=x as std::control::var::ref _ int", "say 3", "3\n"),
            ("our p(x)=x as std::prelude::ref _ int", "say 3", "3\n"),
            (
                "mod std:\n    pub mod prelude:\n        pub struct ref 'a 'b {value:'b}\nour p(x)=x as std::prelude::ref int str",
                "say 3",
                "3\n",
            ),
            (
                "mod owner:\n    pub type seq 'a=list 'a\nour p()=[] as owner::seq int",
                "say: p()",
                "[]\n",
            ),
            (
                "mod owner:\n    pub struct box 'a {v:'a}\nour p(x)=x as owner::box int",
                "say 3",
                "3\n",
            ),
        ] {
            let result = engine.evaluate(&format!("{body}\n{finish}"));
            assert!(result.error.is_none(), "{}", result.encode());
            assert_eq!(result.stdout, expected, "{body}");
        }
    }

    #[test]
    fn ordinary_list_alternative_bindings_are_only_read_after_a_match() {
        let mut engine = Playground::new();
        let source = include_str!(
            "../../../crates/yu-core/tests/fixtures/ordinary-list-alternative-bindings.yu"
        );
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(
            initial.stdout,
            "[3]\n[3]\n[]\n[]\n[4, 5]\n7\n7\n(3, [4])\n(3, [4])\n(3, [4])\n(9, [])\n(9, [])\n"
        );
        let types = initial.types.to_vec();
        let invalid = engine.evaluate("pub f(xs:list int)=case xs: [x,..rs] | [..rs,x]->rs\nsay 3");
        assert!(invalid.stdout.is_empty() && invalid.roots.is_empty());
        assert_eq!(invalid.error.unwrap().message, "NonExhaustiveCase");
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(
            repaired.stdout,
            "[3]\n[3]\n[]\n[]\n[4, 5]\n7\n7\n(3, [4])\n(3, [4])\n(3, [4])\n(9, [])\n(9, [])\n"
        );
        assert_eq!(repaired.types, types);
    }

    #[test]
    fn a_missing_operation_in_an_unused_function_blocks_the_edited_image() {
        let mut engine = Playground::new();
        let source = "act ask:\n    our get: () -> int\nour f()=ask::get()\nsay 1";
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(initial.stdout, "1\n");
        assert_eq!(
            initial
                .types
                .iter()
                .find(|(name, _)| name == "f")
                .unwrap()
                .1,
            Some("() -> [ask] int".into())
        );
        let invalid = source.replace("get()", "missing()");
        let out = engine.evaluate(&invalid);
        assert!(out.stdout.is_empty() && out.roots.is_empty());
        let error = out.error.unwrap();
        assert_eq!(error.message, "Unknown(\"missing\")");
        let start = invalid.find("ask::missing").unwrap();
        assert_eq!(error.start, Some(start));
        assert_eq!(error.end, Some(start + 3));
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, "1\n");
    }

    #[test]
    fn a_missing_enum_constructor_blocks_an_unused_function() {
        let mut engine = Playground::new();
        let source = "enum e:\n    c\nour f()=e::c\nsay 1";
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(initial.stdout, "1\n");
        let invalid = source.replace("e::c", "e::missing()");
        let out = engine.evaluate(&invalid);
        assert!(out.stdout.is_empty() && out.roots.is_empty());
        let issue = out.error.unwrap();
        assert_eq!(issue.message, "Unknown(\"missing\")");
        let start = invalid.find("::missing").unwrap();
        assert_eq!(issue.start, Some(start));
        assert_eq!(issue.end, Some(start + "::missing".len()));
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, "1\n");
    }

    #[test]
    fn an_undeclared_structure_field_type_blocks_the_edited_image() {
        let mut engine = Playground::new();
        let source = "// 日本語 🦋\nstruct s {x:list int}\nsay 1";
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(initial.stdout, "1\n");
        let invalid = source.replace("list int", "list missing");
        let out = engine.evaluate(&invalid);
        assert!(out.stdout.is_empty() && out.roots.is_empty());
        let issue = out.error.unwrap();
        assert_eq!(issue.message, "Unknown(\"missing\")");
        let start = invalid.find("missing").unwrap();
        assert_eq!(issue.start, Some(start));
        assert_eq!(issue.end, Some(start + 7));
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, "1\n");
    }

    #[test]
    fn a_type_alias_used_as_a_value_namespace_blocks_the_edited_image() {
        let mut engine = Playground::new();
        let source = "enum e:\n    c\ntype te=e\nour f()=e::c\nsay 1";
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(initial.stdout, "1\n");
        let invalid = source.replace("e::c", "te::c");
        let out = engine.evaluate(&invalid);
        assert!(out.stdout.is_empty() && out.roots.is_empty());
        let issue = out.error.unwrap();
        assert_eq!(issue.message, "Unknown(\"te\")");
        let start = invalid.rfind("te::c").unwrap();
        assert_eq!(issue.start, Some(start));
        assert_eq!(issue.end, Some(start + 2));
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, "1\n");
    }

    #[test]
    fn an_undeclared_enum_payload_type_blocks_the_edited_image() {
        let mut engine = Playground::new();
        let source = "// 編集 🦋\nenum e:\n    c list int\nsay 1";
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(initial.stdout, "1\n");
        let invalid = source.replace("list int", "list missing");
        let out = engine.evaluate(&invalid);
        assert!(out.stdout.is_empty() && out.roots.is_empty());
        let issue = out.error.unwrap();
        assert_eq!(issue.message, "Unknown(\"missing\")");
        let start = invalid.find("missing").unwrap();
        assert_eq!(issue.start, Some(start));
        assert_eq!(issue.end, Some(start + 7));
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, "1\n");
    }

    #[test]
    fn missing_declared_operation_is_rejected_after_an_edit() {
        let mut p = Playground::new();
        let source = "act ask:\n    our get: () -> int\nour f()=ask::get()\nsay 3";
        let good = p.evaluate(source);
        assert!(good.error.is_none());
        assert_eq!(good.stdout, "3\n");
        let start = source.rfind("get").unwrap();
        let bad: serde_json::Value =
            serde_json::from_str(&p.run_edit(start, start + 3, "missing")).unwrap();
        let owner = source.rfind("ask::get").unwrap();
        assert_eq!(bad["error"]["message"], "Unknown(\"missing\")");
        assert_eq!(bad["error"]["start"], owner);
        assert_eq!(bad["error"]["end"], owner + 3);
        assert_eq!(bad["stdout"], "");
    }

    #[test]
    fn an_inline_module_keeps_its_band_operations_during_edits() {
        let mut engine = Playground::new();
        let source = "mod o:\n    our act query:\n        our get: () -> int\n        our run(x: [_] _) = catch x:\n            query::get(), k -> k 5\nuse o::query as q\nsay: (q::get()).run";
        let initial = engine.evaluate(source);
        assert!(initial.error.is_none(), "{}", initial.encode());
        assert_eq!(initial.stdout, "5\n");
        let invalid = source.replace("q::get", "q::missing");
        let failure = engine.evaluate(&invalid);
        assert!(failure.error.is_some(), "{}", failure.encode());
        assert!(failure.stdout.is_empty() && failure.roots.is_empty());
        let repaired = engine.evaluate(source);
        assert!(repaired.error.is_none(), "{}", repaired.encode());
        assert_eq!(repaired.stdout, "5\n");
    }

    #[test]
    fn members_keep_their_band_during_edits() {
        let mut engine = Playground::new();
        // One program is one band, so an inline module shares its `our` members.
        let source = "mod o:\n    pub struct p {v: int} with:\n        our q.twice = q.v * 2\n    pub make() = p {v: 4,}\nsay: o::make().twice";
        for (text, stdout) in [
            (source.to_owned(), "8\n"),
            (source.replace("v: 4", "v: 5"), "10\n"),
            (source.replace("our q", "pub q"), "8\n"),
        ] {
            let out = engine.evaluate(&text);
            assert!(out.error.is_none(), "{}", out.encode());
            assert_eq!(out.stdout, stdout);
        }
        // The library is another band.
        let hidden = "use std::physics::*\nsay: world::advance 1";
        for text in [hidden.to_owned(), hidden.replace('1', "2")] {
            let out = engine.evaluate(&text);
            assert_eq!(out.error.unwrap().message, "Unknown(\"advance\")");
            assert_eq!(out.stdout, "");
        }
        assert_eq!(engine.evaluate(source).stdout, "8\n");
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
