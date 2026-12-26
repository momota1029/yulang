#![cfg(feature = "syntax")]

use std::process::Command;

fn cli(mode: &str, program: &str) -> std::process::Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args([mode, "-"])
        .stdin(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(program.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn missing_yumark_body_points_to_the_colon_and_shows_the_original_header() {
    let program = "...\r\n[図]:wrap:  \r\n本文";
    let start = program.find("本文").unwrap();
    for mode in ["run", "check"] {
        let output = cli(mode, program);
        assert!(!output.status.success());
        let error = String::from_utf8(output.stderr).unwrap();
        for detail in [
            &format!("{start}..{start}: expected an indented Yumark body"),
            "line 2, column 9",
            "2 | [図]:wrap:",
            "line 3, column 1",
            "3 | 本文",
            "Indent the first nonblank line more than the command line.",
            "\n    [図]:wrap:\n        Text",
        ] {
            assert!(error.contains(detail), "missing {detail:?} in {error}");
        }
    }
}

#[test]
fn directed_argument_conflicts_reach_both_cli_renderers() {
    for (program, actual, required) in [
        ("my f(p: int -> unit) = p\nf 2", "int", "function"),
        ("my f(p: int) = p\nf (\\x -> x)", "function", "int"),
        (
            "my f(p: int) = p\nf (:some 2)",
            "polymorphic variant {some}",
            "int",
        ),
        (
            "my f(p: int -> unit) = p\nf {z: 2, x: 1}",
            "record {x, z}",
            "function",
        ),
        (
            "struct point { x: int }\nmy f(p: point) = p\nf {x: 2}",
            "record {x}",
            "point",
        ),
        ("my f(p: int) = p\nf (1, 2)", "tuple(2)", "int"),
        ("my x = 1 2\nx", "int", "function"),
    ] {
        let detail =
            format!("type shape `{actual}` is not compatible with required shape `{required}`");
        for mode in ["run", "check"] {
            let output = cli(mode, program);
            assert!(!output.status.success(), "{program}");
            let stderr = String::from_utf8(output.stderr).unwrap();
            assert!(stderr.contains(&detail), "{program}\n{stderr}");
            if mode == "check" {
                assert!(
                    stderr.contains("<stdin>.yu:") && stderr.contains("InconsistentTypes"),
                    "{stderr}"
                );
            } else {
                assert!(stderr.contains("run `yulang check`"), "{stderr}");
            }
        }
    }
}

#[test]
fn a_tag_conflict_shows_the_labels_and_the_direct_argument() {
    for (src, tags) in [
        ("my f(p:int) = p\nf (:some 2)", "{some}"),
        (
            "my f(p:int) = p\nmy g b = if b: :z else: :a 2\nf (g true)",
            "{a, z}",
        ),
    ] {
        let output = cli("check", src);
        let err = String::from_utf8(output.stderr).unwrap();
        let range = format!("{}..{}", src.rfind('(').unwrap(), src.len());
        assert!(!output.status.success());
        assert!(
            err.contains(&format!("type shape `polymorphic variant {tags}`")),
            "{err}"
        );
        assert!(
            err.contains(&format!("{range}: InconsistentTypes")),
            "{err}"
        );
    }
    for (ty, tags) in [(":{some int, ready}", "{ready, some}"), (":{}", "{}")] {
        let output = cli("check", &format!("my f(p: {ty}) = 0\nf 1"));
        let err = String::from_utf8(output.stderr).unwrap();
        assert!(!output.status.success());
        assert!(
            err.contains(&format!("required shape `polymorphic variant {tags}`")),
            "{err}"
        );
    }
}

#[test]
fn scalar_field_demands_retain_their_name_and_required_record() {
    for (src, actual, field) in [
        ("1.a", "int", "a"),
        ("true.colour", "bool", "colour"),
        ("our f () = \"text\".missing", "str", "missing"),
    ] {
        let report = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(["run", "-e", src])
            .output()
            .unwrap();
        assert!(!report.status.success());
        assert_eq!(
            String::from_utf8(report.stderr).unwrap(),
            format!(
                "compile error [yulang.lowering]: source has lowering errors\n  detail: type shape `{actual}` is not compatible with required shape `record {{{field}}}`\n  hint: run `yulang check` to see source ranges before running\n"
            )
        );
    }
    let lib = yu_core::effect::nominal::syntax::Prelude::standard().unwrap();
    let (_, types) = lib
        .inspect_script("our project x = x.colour".into())
        .unwrap();
    assert_eq!(types[0].1.as_deref(), Some("{colour: 'a} -> 'a"));
}

#[test]
fn a_missing_display_instance_highlights_the_method_name() {
    let out = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["run", "-e", "my id x=x\n(\"あ\", id.show)"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let message = String::from_utf8(out.stderr).unwrap();
    for text in [
        "compile error [yulang.unresolved-method]",
        "line 2, column 10",
        "2 | (\"あ\", id.show)",
        "|          ^^^^",
    ] {
        assert!(message.contains(text), "{message}");
    }
    let ok = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["run", "--print-roots", "-e", "({show: 7,}.show, 42.show)"])
        .output()
        .unwrap();
    assert!(ok.status.success());
    assert_eq!(ok.stdout, b"run roots [(7, \"42\")]\n");
}

#[test]
fn a_method_error_in_a_child_shows_both_the_file_and_its_source_line() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    std::fs::write(&entry, "mod needs;").unwrap();
    std::fs::write(dir.path().join("needs.yu"), "my id x=x\nmy shown = id.show").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .arg("run")
        .arg(entry)
        .output()
        .unwrap();
    assert!(!out.status.success());
    let message = String::from_utf8(out.stderr).unwrap();
    assert!(message.contains("needs.yu:"), "{message}");
    assert!(message.contains("2 | my shown = id.show"), "{message}");
}

#[test]
fn role_diagnostics_show_the_receiver_or_the_matching_declarations() {
    let role = "role R 'a:\n    our a.foo: int\n";
    let run = |source: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(["run", "-e", source])
            .output()
            .unwrap();
        assert!(!output.status.success() && output.stdout.is_empty());
        String::from_utf8(output.stderr).unwrap()
    };
    let missing = run(&format!("{role}\n1.foo"));
    assert!(missing.contains("[yulang.unresolved-method]"), "{missing}");
    assert!(missing.contains("for receiver int"), "{missing}");
    let ambiguous = run(&format!(
        "{role}\nimpl int: R:\n    our x.foo = 1\n\nimpl int: R:\n    our x.foo = 2\n\n1.foo"
    ));
    assert!(
        ambiguous.contains("[yulang.ambiguous-method]"),
        "{ambiguous}"
    );
    assert_eq!(ambiguous.matches("candidate: R.foo").count(), 2);
    let positions: Vec<_> = ambiguous
        .lines()
        .filter_map(|l| l.trim().strip_prefix("--> "))
        .collect();
    assert_eq!(
        positions,
        [
            "line 10, column 3",
            "line 5, column 11",
            "line 8, column 11"
        ]
    );
}

#[test]
fn overapplied_constructor_reports_both_constraints_in_application_order() {
    for (suffix, count) in [("", 1), (" point { x: 1, y: 2 }", 2)] {
        let source = format!(
            "struct point {{ y: int, x: int }} derives Eq\npoint {{ x: 1, y: 2 }}.eq{suffix}"
        );
        let out = Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(["run", "-e", &source])
            .output()
            .unwrap();
        assert!(!out.status.success() && out.stdout.is_empty());
        let stderr = String::from_utf8(out.stderr).unwrap();
        let details: Vec<_> = stderr
            .lines()
            .filter(|line| line.contains("detail:"))
            .collect();
        assert_eq!(details.len(), count, "{stderr}");
        assert!(
            details[count - 1].ends_with(
                "type shape `function` is not compatible with required shape `record {x, y}`"
            ),
            "{stderr}"
        );
        if count == 2 {
            assert!(
                details[0].ends_with(
                    "type shape `point` is not compatible with required shape `function`"
                ),
                "{stderr}"
            );
        }
    }
}

#[test]
fn scalar_witnesses_follow_the_selected_declaration_and_fresh_calls() {
    use yu_core::effect::nominal::syntax::{OriginKind, Prelude};
    let lib = Prelude::standard().unwrap();
    for (program, required, actual, kind, expected_ty, actual_ty) in [
        (
            "my f(x): int = true",
            "int",
            "true",
            OriginKind::TypeAnnotation,
            "int",
            "bool",
        ),
        (
            "my f(x: int): bool = x",
            "bool",
            "x",
            OriginKind::TypeAnnotation,
            "bool",
            "int",
        ),
        (
            "my id x = x\nmy n: int = id true",
            "int",
            "true",
            OriginKind::TypeAnnotation,
            "int",
            "bool",
        ),
        (
            "my f(x: bool) = x\nf true\nf(42)",
            "bool",
            "42",
            OriginKind::TypeAnnotation,
            "bool",
            "int",
        ),
        (
            "my f x = if x: 1 else: 2\nmy h y = if y: 1 else: 2\nmy g = h\ng 42",
            "y",
            "42",
            OriginKind::Requirement,
            "bool",
            "int",
        ),
        (
            "my h x y = if y: x else: 2\nmy g = h 1\ng 42",
            "y",
            "42",
            OriginKind::Requirement,
            "bool",
            "int",
        ),
        (
            "my f x = if x: 1 else: 2\nmy g y = f y\ng 42",
            "x",
            "42",
            OriginKind::Requirement,
            "bool",
            "int",
        ),
        (
            "my x = 1 2",
            "1",
            "1",
            OriginKind::Requirement,
            "function",
            "int",
        ),
    ] {
        let diagnostic = lib.compile_script(program.into()).err().unwrap();
        let origins = diagnostic.origins.unwrap_or_else(|| panic!("{program}"));
        let expected = origins.expected;
        let got = origins.actual;
        assert_eq!(expected.kind, kind, "{program}");
        assert_eq!(got.kind, OriginKind::Expression, "{program}");
        assert_eq!(expected.ty, expected_ty, "{program}");
        assert_eq!(got.ty, actual_ty, "{program}");
        assert_eq!(&program[expected.range.clone()], required, "{program}");
        assert_eq!(&program[got.range.clone()], actual, "{program}");
        if kind == OriginKind::Requirement && expected_ty == "bool" {
            assert_eq!(
                expected.range.start,
                program.rfind(&format!("if {required}:")).unwrap() + 3
            );
        }
    }
    let missing = lib
        .compile_script("my x: int = missing".into())
        .err()
        .unwrap();
    assert!(missing.origins.is_none());
    assert!(lib.compile_script("my x: float = 1\nx".into()).is_ok());
}

#[test]
fn both_commands_render_utf8_origins_before_the_original_diagnostic() {
    for mode in ["run", "check"] {
        let report = cli(mode, r#"my n: int = "あ""#);
        assert!(!report.status.success());
        let message = String::from_utf8(report.stderr).unwrap();
        for expected in [
            "note: expected type comes from this type annotation: int",
            "note: actual type comes from this expression: str",
            "line 1, column 13",
            "<stdin>.yu:12..17: InconsistentTypes",
        ] {
            assert!(message.contains(expected), "{message}");
        }
    }
}

#[test]
fn a_requirement_from_the_result_is_not_attributed_to_the_callee() {
    use yu_core::effect::nominal::syntax::Prelude;
    let lib = Prelude::standard().unwrap();
    for call in ["f(42)", "f 42"] {
        let src = format!("my f(x) = if x: 1 else: 2\n{call}");
        let origins = lib
            .compile_script(src.clone().into())
            .err()
            .unwrap()
            .origins
            .unwrap();
        assert_eq!(&src[origins.expected.range], "x");
        assert_eq!(&src[origins.actual.range], "42");
        let callee = origins.callee.unwrap();
        assert_eq!(callee.range.start, src.find(call).unwrap());
        assert_eq!(&src[callee.range], "f");
        assert_eq!(callee.ty, "bool");
    }
    let err = lib
        .compile_script("my id x = x\nmy n: int = id true".into())
        .err()
        .unwrap();
    assert!(err.origins.unwrap().callee.is_none());
}
