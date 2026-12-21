#![cfg(feature = "syntax")]
//! The experimental CLI is explicit at build time and per invocation.
use std::process::{Command, Output};

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn ordinary_execution_and_script_arguments_do_not_select_cps() {
    let out = cli(&[
        "run",
        "--print-roots",
        "-e",
        "args::get()",
        "--",
        "--experimental-cps",
    ]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"run roots [[\"--experimental-cps\"]]\n");
}

#[cfg(not(feature = "cps-experiment"))]
#[test]
fn missing_feature_is_reported_before_opening_the_file() {
    let out = cli(&["run", "--experimental-cps", "missing.yu"]);
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("--features cps-experiment"));
}

#[cfg(feature = "cps-experiment")]
mod enabled {
    use super::*;
    use std::{io::Write, process::Stdio};

    #[test]
    fn recursive_method_checking_reaches_a_diagnostic_or_a_normal_result() {
        let src = r#"struct row { value:int } with:
    our r.sum n = if n==0: 0 else: r.value + r.sum(n-1)
say: row {value:2} .sum 3"#;
        let normal = cli(&["run", "-e", src]);
        let experimental = cli(&["run", "--experimental-cps", "-e", src]);
        assert_eq!(normal.status.code(), experimental.status.code());
        for out in [normal, experimental] {
            match out.status.code() {
                Some(0) => assert_eq!(out.stdout, b"6\n"),
                Some(1) => {
                    assert!(out.stdout.is_empty());
                    assert!(
                        String::from_utf8_lossy(&out.stderr).contains("<eval>.yu:"),
                        "{out:?}"
                    );
                }
                _ => panic!("abnormal exit during checking: {out:?}"),
            }
        }
    }

    #[test]
    fn files_resume_at_the_right_handlers_and_emit_each_line_once() {
        for (name, expected) in [
            ("alternating", "148\n254\n"),
            ("multi-fold", "8182\n"),
            ("protected", "501\n"),
            ("rebind", "22\n44\n"),
        ] {
            let path = format!(
                "{}/../../tools/continuations/cps/examples/{name}.yu",
                env!("CARGO_MANIFEST_DIR")
            );
            let result = cli(&["run", "--experimental-cps", &path]);
            assert!(
                result.status.success() && result.stderr.is_empty(),
                "{name}: {result:?}"
            );
            assert_eq!(result.stdout, expected.as_bytes());
            let normal = cli(&["run", &path]);
            assert!(normal.status.success(), "{name}: {normal:?}");
            assert_eq!(result.stdout, normal.stdout);
        }
    }

    #[test]
    fn inline_and_piped_programs_use_the_same_entry() {
        let text = "my n = 9223372036854775807\nsay (n + 1)\nsay (n > 1)\nsay ()";
        for out in [
            cli(&["--experimental-cps", "-e", text]),
            cli(&["run", &format!("--eval={text}"), "--experimental-cps"]),
            {
                let mut cmd = Command::new(env!("CARGO_BIN_EXE_yulang"))
                    .args(["run", "--experimental-cps", "-"])
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .unwrap();
                cmd.stdin
                    .take()
                    .unwrap()
                    .write_all(text.as_bytes())
                    .unwrap();
                cmd.wait_with_output().unwrap()
            },
        ] {
            assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
            assert_eq!(out.stdout, b"9223372036854775808\ntrue\n()\n");
        }
    }

    #[test]
    fn unsupported_input_cannot_fall_back_or_emit_a_prefix() {
        let text = "say 1\nsay (args::get())";
        let out = cli(&["run", "--experimental-cps", "-e", text]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            error.contains("<eval>.yu:15..20: outside the experimental CPS subset"),
            "{error}"
        );
        assert!(error.contains("without --experimental-cps"));
        let normal = cli(&["run", "-e", text]);
        assert!(normal.status.success(), "{normal:?}");
        assert_eq!(normal.stdout, b"1\n[]\n");
    }

    #[test]
    fn front_end_diagnostics_keep_priority_and_source_ranges() {
        for text in [
            "say (true + 1)",
            "say unbound",
            "act a:\n    our get: () -> int\nsay (a::get())",
        ] {
            let normal = cli(&["run", "-e", text]);
            let out = cli(&["run", "--experimental-cps", "-e", text]);
            assert!(
                !normal.status.success() && !normal.stderr.is_empty(),
                "{normal:?}"
            );
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            assert_eq!(out.stderr, normal.stderr, "{text}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn diagnostics_in_a_sibling_module_precede_the_subset_check() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("main.yu");
        let child = dir.path().join("helper.yu");
        std::fs::write(&file, "mod helper;\nsay 42").unwrap();
        std::fs::write(&child, "type item = {tag:int,tag:int}").unwrap();
        let file = file.to_str().unwrap();
        let normal = cli(&["run", file]);
        let out = cli(&["run", "--experimental-cps", file]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("helper.yu:"),
            "{out:?}"
        );
        assert_eq!(out.stderr, normal.stderr);
        std::fs::write(&child, "pub x = 1").unwrap();
        let out = cli(&["run", "--experimental-cps", file]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("outside the experimental CPS subset"),
            "{out:?}"
        );
    }

    #[test]
    fn accepts_text_and_charges_every_recursive_call() {
        let text = "my f n = if n < 2: n else: f(n-1) + f(n-2)\nsay \"abc\"\nsay (f 4)";
        let out = cli(&["run", "--experimental-cps", "--depth", "5", "-e", text]);
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        assert_eq!(out.stdout, b"abc\n3\n");
        for depth in ["0", "4"] {
            let out = cli(&["run", "--experimental-cps", "--depth", depth, "-e", text]);
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("call depth exceeded"),
                "{out:?}"
            );
        }
    }

    #[test]
    fn rejects_incompatible_options_before_io() {
        for extra in [
            &["--host", "native"][..],
            &["--host=unsupported"],
            &["--print-roots"],
            &["-o", "ignored.pdf"],
            &["--experimental-cps"],
            &["--", "arg"],
        ] {
            let mut args = vec!["run", "--experimental-cps", "missing.yu"];
            args.extend_from_slice(extra);
            let out = cli(&args);
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("usage:"),
                "{out:?}"
            );
        }
    }
}
