#![cfg(feature = "syntax")]
//! Ordinary execution selects an image before publishing output.
//! The experimental option still requires the source compiler to succeed.
use std::process::{Command, Output};

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn run_allows_a_hundred_thousand_pending_calls_and_honors_a_smaller_limit() {
    let src = "my add n = if n == 0: 0 else: n + add (n - 1)\nsay: add 100000";
    for flags in [
        &[][..],
        #[cfg(feature = "cps-experiment")]
        &["--experimental-cps"][..],
    ] {
        let out = cli(&[&["run"][..], flags, &["-e", src]].concat());
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"5000050000\n");
        let limited = cli(&[&["run"][..], flags, &["--depth", "65536", "-e", src]].concat());
        assert!(!limited.status.success());
        assert!(limited.stdout.is_empty());
        assert!(String::from_utf8_lossy(&limited.stderr).contains("call depth exceeded"));
    }
}

#[test]
fn unused_struct_formal_has_value_kind_before_running_the_body() {
    let base = "struct spare 'h 'a {v:'a}\n";
    for flags in [
        &[][..],
        #[cfg(feature = "cps-experiment")]
        &["--experimental-cps"][..],
    ] {
        for (actual, good) in [("'e", false), ("(list int)", true)] {
            let src = format!("{base}our hold(x:spare {actual} int,f:()->['e] int)=7\nsay 3");
            let out = cli(&[&["run"][..], flags, &["-e", &src]].concat());
            if good {
                assert!(out.status.success(), "{out:?}");
                assert_eq!(out.stdout, b"3\n");
            } else {
                let at = src.find("'e").unwrap();
                let second = src.rfind("'e").unwrap();
                let diagnosis = format!(
                    "{second}..{}: InconsistentKinds {{ expected: \"Row\", actual: \"Type\", first: {at}..{} }}",
                    second + 2,
                    at + 2
                );
                assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
                assert!(
                    String::from_utf8_lossy(&out.stderr).contains(&diagnosis),
                    "{out:?}"
                );
            }
        }
    }
}

#[test]
fn stored_row_witness_reaches_a_dormant_signature_through_a_forward_declaration() {
    let prefix = "struct outer 'p {v:leaf 'p}\nstruct leaf 'r {f:()->['r] int}\n";
    for flags in [
        &[][..],
        #[cfg(feature = "cps-experiment")]
        &["--experimental-cps"][..],
    ] {
        for (other, ok) in [("'e", false), ("'a", true)] {
            let src = format!("{prefix}our hold(x:outer (('e)),v:{other})=7\nsay 3");
            let out = cli(&[&["run"][..], flags, &["-e", &src]].concat());
            if ok {
                assert!(out.status.success(), "{out:?}");
                assert_eq!(out.stdout, b"3\n");
            } else {
                let first = src.find("'e").unwrap();
                let second = src.rfind("'e").unwrap();
                let diagnostic = format!(
                    "{second}..{}: InconsistentKinds {{ expected: \"Type\", actual: \"Row\", first: {first}..{} }}",
                    second + 2,
                    first + 2
                );
                assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
                assert!(
                    String::from_utf8_lossy(&out.stderr).contains(&diagnostic),
                    "{out:?}"
                );
            }
        }
    }
}

#[test]
fn non_label_sigils_start_case_and_catch_subjects() {
    let src = include_str!("fixtures/sigil-scrutinees.yu");
    let out = cli(&["run", "-e", src]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"42\n42\n42\n42\n1\n7\n");
}

#[test]
fn a_method_driven_traversal_is_selected_before_the_first_output() {
    let prefix = r#"struct bag 'a { xs:list 'a } with:
    our p.fold z f = p.xs.fold z f
my b = bag {xs:[1,2,3]}
say "start"
"#;
    for (body, expected) in [
        (r#"say: b.map: \i -> i * 2"#, "start\n[2, 4, 6]\n"),
        (
            "for i in b:\n    if i == 3: last\n    say i",
            "start\n1\n2\n",
        ),
    ] {
        let src = format!("{prefix}{body}");
        let out = cli(&["run", "-e", &src]);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, expected.as_bytes());
        #[cfg(feature = "cps-experiment")]
        {
            let out = cli(&["run", "--experimental-cps", "-e", &src]);
            assert!(!out.status.success(), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
        }
    }
}

#[test]
fn named_unit_arm_is_not_an_outer_value() {
    let src = include_str!("fixtures/labeled-unit-binding.yu");
    let out = cli(&["run", "--print-roots", "-e", src]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"()\n()\nrun roots [(), (42, 41)]\n");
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

#[cfg(any(unix, windows))]
#[path = "cli_cps/cache.rs"]
mod cache;
#[path = "cli_cps/conversions.rs"]
mod conversions;
#[path = "cli_cps/host.rs"]
mod host;
#[path = "cli_cps/linked.rs"]
mod linked;

mod ordinary {
    use super::*;
    use yu_core::effect::nominal::syntax::{
        Prelude,
        script::{RunError, RunTarget, ScriptError},
    };

    #[test]
    fn the_checked_partition_uses_registers_and_validates_unused_declarations_later() {
        let lib = Prelude::standard().unwrap();
        for (text, expected, late) in [
            (
                include_str!("../../../tools/continuations/cps/workloads/state.yu"),
                "7\n",
                false,
            ),
            (
                "my fib n = if n < 2: n else: fib(n-1)+fib(n-2)\nsay (fib 10)",
                "55\n",
                false,
            ),
            ("say 41\nmy bad(x:int):int = x + false", "41\n", true),
            ("say ('$x$).mathml", "<mrow><mi>x</mi></mrow>\n", false),
        ] {
            let mut bytes = Vec::new();
            let result = lib.run_selected(text.into(), None, false, true, |target| {
                let RunTarget::Registers(program) = target else {
                    panic!("a supported script should use registers: {text}")
                };
                program.run_to(&mut bytes, 65_536)?;
                Ok(Vec::new())
            });
            assert_eq!(bytes, expected.as_bytes());
            if late {
                assert!(matches!(result, Err(ScriptError::AfterRun(_))));
            } else {
                result.unwrap();
            }
        }
    }

    #[test]
    fn a_rebound_function_does_not_replace_an_earlier_alias_or_replay_output() {
        let src = r#"say "once"
my f x =
    my a = if x > 2: 1 else: x
    (a, a + a, a + a * a)
my g = f
my f n = n + 99
say: g 4
say: g 4.0
say: g 7
say: f 3"#;
        let out = cli(&["run", "-e", src]);
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        assert_eq!(
            out.stdout,
            b"once\n(1, 2, 2)\n(1, 2.0, 2.0)\n(1, 2, 2)\n102\n"
        );
    }

    #[test]
    fn errors_keep_committed_output_and_do_not_retry() {
        let source = "my f n = if n < 2: n else: f(n-1)+f(n-2)\nsay \"abc\"\nsay (f 4)";
        let out = cli(&["run", "--depth", "4", "-e", source]);
        assert!(!out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"abc\n");
        assert_eq!(out.stderr, b"call depth exceeded (adjust with --depth N)\n");

        let out = cli(&[
            "run",
            "-e",
            "print \"a\"\nsay 41\nmy bad(x:int):int = x + false\nbuiltin::abort \"done\"",
        ]);
        assert!(!out.status.success(), "{out:?}");
        assert_eq!(out.stdout, b"a41\n");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.starts_with("done\ntype mismatch"), "{err}");
        assert!(err.contains("<eval>.yu:"), "{err}");
    }

    #[test]
    fn a_failed_write_precedes_the_next_instruction() {
        let lib = Prelude::standard().unwrap();
        let mut bytes = [0u8; 3];
        let answer = lib.run_selected(
            "print \"abcdef\"\nbuiltin::abort \"later\"".into(),
            None,
            false,
            true,
            |target| {
                let RunTarget::Registers(program) = target else {
                    panic!("expected registers")
                };
                program.run_to(&mut &mut bytes[..], 100)?;
                Ok(Vec::new())
            },
        );
        assert_eq!(&bytes, b"abc");
        assert!(
            matches!(answer, Err(ScriptError::Runtime(RunError::Io(e))) if e.kind() == std::io::ErrorKind::WriteZero)
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn host_file_effects_are_not_repeated_after_an_abort() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("例.txt");
        std::fs::write(&file, "before").unwrap();
        let source = format!(
            r#"my path = std::text::path::of_bytes (std::text::str::to_bytes {file:?})
my old = std::io::file::text_with path: \s -> (s, s + "!")
say old
builtin::abort "done""#
        );
        let out = cli(&["run", "-e", &source]);
        assert!(!out.status.success());
        assert_eq!(out.stdout, b"before\n");
        assert_eq!(out.stderr, b"done\n");
        assert_eq!(std::fs::read_to_string(file).unwrap(), "before!");
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn linked_modules_execute_once_after_checking() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("main.yu");
        std::fs::write(dir.path().join("helper.yu"), "pub x = 41").unwrap();
        std::fs::write(&file, "mod helper;\nsay 1\nsay: helper::x + 1").unwrap();
        let output = cli(&["run", file.to_str().unwrap()]);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"1\n42\n");
    }
}

#[test]
fn a_missing_projection_in_a_used_function_prevents_output_in_both_execution_modes() {
    let prefix = "struct point {x:int}\n";
    for flags in [
        &[][..],
        #[cfg(feature = "cps-experiment")]
        &["--experimental-cps"][..],
    ] {
        for (body, call, expected) in [
            ("b.(x,x)", "pick(point {x:2,})", "(2, 2)\n"),
            (
                "b.{first:x,second:x}",
                "pick(point {x:2,})",
                "{first: 2, second: 2}\n",
            ),
        ] {
            let source = format!("{prefix}pub pick(b:point)={body}\nsay: {call}");
            let valid = cli(&[&["run"][..], flags, &["-e", &source]].concat());
            assert!(valid.status.success(), "{valid:?}");
            assert_eq!(valid.stdout, expected.as_bytes());
        }
        for body in ["b.(x,missing)", "b.{first:x,second:missing}"] {
            for (suffix, deferred) in [("", flags.is_empty()), ("\nsay: pick(point {x:2,})", false)]
            {
                let source = format!("{prefix}pub pick(b:point)={body}\nsay 42{suffix}");
                let invalid = cli(&[&["run"][..], flags, &["-e", &source]].concat());
                assert!(!invalid.status.success(), "{invalid:?}");
                // The experimental command compiles the whole source.
                // Only an unused declaration in a normal run can wait.
                let output = if deferred { b"42\n".as_slice() } else { b"" };
                assert_eq!(invalid.stdout, output, "{invalid:?}");
                let stderr = String::from_utf8_lossy(&invalid.stderr);
                assert!(stderr.contains("record {missing}"), "{stderr}");
            }
        }
    }
}

#[test]
fn linked_missing_written_fields_fail_before_any_cli_output() {
    use std::{io::Write, process::Stdio};
    // The experimental CPS route deliberately does not accept module
    // declarations. Test linked modules through the supported ordinary route.
    for (prefix, ty) in [
        ("mod m:\n    pub struct point {x:int}\n", "m::point"),
        (
            "mod m:\n    pub struct point {x:int}\nuse m::point as alias\n",
            "alias",
        ),
    ] {
        for body in ["p.missing", "p.(x,missing)", "p.{first:x,second:missing}"] {
            let source = format!("{prefix}pub pick(p:{ty})={body}\nsay 42");
            let mut check = Command::new(env!("CARGO_BIN_EXE_yulang"))
                .args(["check", "--types", "-"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            check
                .stdin
                .take()
                .unwrap()
                .write_all(source.as_bytes())
                .unwrap();
            let checked = check.wait_with_output().unwrap();
            assert!(!checked.status.success(), "{source}: {checked:?}");
            assert!(String::from_utf8_lossy(&checked.stderr).contains("Unknown(\"missing\")"));
            let run = cli(&["run", "-e", &source]);
            assert!(!run.status.success(), "{source}: {run:?}");
            assert!(run.stdout.is_empty(), "{run:?}");
            assert!(
                String::from_utf8_lossy(&run.stderr).contains("record {missing}"),
                "{run:?}"
            );
        }
    }
}
