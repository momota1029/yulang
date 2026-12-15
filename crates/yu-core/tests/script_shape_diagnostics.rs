#![cfg(feature = "syntax")]

use std::process::Command;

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
            let output = child.wait_with_output().unwrap();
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
