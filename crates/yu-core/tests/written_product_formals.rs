#![cfg(feature = "syntax")]
//! A positional argument must be matched in full, even when the
//! function is never invoked. Only a component written as never
//! leaves the other tests without a value to miss.
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

fn negatives() -> Vec<(String, String)> {
    serde_json::from_str(include_str!("fixtures/written-product-formals.json")).unwrap()
}

fn controls() -> Vec<(String, String)> {
    serde_json::from_str(include_str!(
        "fixtures/written-product-formal-controls.json"
    ))
    .unwrap()
}

#[test]
fn closed_product_formals_reject_refutable_leaves() {
    let lib = Prelude::standard().unwrap();
    for (source, leaf) in negatives() {
        let start = source.find(&leaf).unwrap();
        let range = start..start + leaf.len();
        let Err(Error::Script(cps)) = lib.compile_cps_program_at(source.clone().into(), None)
        else {
            panic!("expected the source check to reject {source}");
        };
        for diagnostic in [
            lib.compile_script(source.clone().into())
                .err()
                .expect(&source),
            lib.inspect_script(source.clone().into())
                .err()
                .expect(&source),
            cps,
        ] {
            assert_eq!(
                diagnostic.cause,
                Cause::RefutableParameter,
                "{source}: {diagnostic:?}"
            );
            assert_eq!(diagnostic.range, range, "{source}");
        }
    }
    for (source, expected) in controls() {
        let (script, _) = lib
            .inspect_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let mut stdout = Vec::new();
        script.run(&mut stdout, 65536).unwrap();
        assert_eq!(stdout, expected.as_bytes(), "{source}");
        assert_eq!(
            lib.compile_cps_program_at(source.clone().into(), None)
                .unwrap_or_else(|e| panic!("{source}: {e:?}"))
                .run(65536)
                .unwrap(),
            stdout,
            "{source}"
        );
    }
}

#[test]
fn written_product_formals_match_at_the_cli_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("product.yu");
    for (source, leaf) in negatives() {
        fs::write(&path, &source).unwrap();
        let start = source.find(&leaf).unwrap();
        for mode in [
            vec!["run"],
            vec!["check", "--types-full"],
            #[cfg(feature = "cps-experiment")]
            vec!["run", "--experimental-cps"],
        ] {
            let out = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(mode)
                .arg(&path)
                .output()
                .unwrap();
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{source}: {out:?}"
            );
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(&format!(
                    ":{start}..{}: RefutableParameter",
                    start + leaf.len()
                )),
                "{source}: {stderr}"
            );
        }
    }
    for (source, expected) in controls() {
        fs::write(&path, &source).unwrap();
        for mode in [
            vec!["run"],
            #[cfg(feature = "cps-experiment")]
            vec!["run", "--experimental-cps"],
        ] {
            let out = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(mode)
                .arg(&path)
                .output()
                .unwrap();
            assert!(out.status.success(), "{source}: {out:?}");
            assert_eq!(out.stdout, expected.as_bytes(), "{source}");
        }
    }
}

// The field type can come from another module, but the interpretation
// of true in the pattern belongs to the caller. An opened constructor
// is not a builtin literal; leave that case to ordinary pattern typing.
#[test]
fn record_aliases_keep_the_pattern_scope() {
    let cases: Vec<(String, bool)> =
        serde_json::from_str(include_str!("fixtures/written-product-formal-lexical.json")).unwrap();
    let lib = Prelude::standard().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("lexical.yu");
    for (source, literal) in cases {
        let start = source.rfind("true").unwrap();
        let range = start..start + "true".len();
        let script = lib.compile_script(source.clone().into());
        let inspection = lib.inspect_script(source.clone().into());
        let cps = lib.compile_cps_program_at(source.clone().into(), None);
        if literal {
            let Err(Error::Script(cps)) = cps else {
                panic!("expected the source check to reject {source}")
            };
            for issue in [
                script.err().expect(&source),
                inspection.err().expect(&source),
                cps,
            ] {
                assert_eq!(
                    issue.cause,
                    Cause::RefutableParameter,
                    "{source}: {issue:?}"
                );
                assert_eq!(issue.range, range, "{source}");
            }
        } else {
            let (inspected, _) = inspection.unwrap_or_else(|e| panic!("{source}: {e:?}"));
            for executable in [
                script.unwrap_or_else(|e| panic!("{source}: {e:?}")),
                inspected,
            ] {
                let mut stdout = Vec::new();
                executable.run(&mut stdout, 65536).unwrap();
                assert_eq!(stdout, b"2\n", "{source}");
            }
            // Inline modules may still be outside the experimental
            // runtime subset, but the source check must accept them.
            match cps {
                Ok(program) => assert_eq!(program.run(65536).unwrap(), b"2\n"),
                Err(Error::OutsideSubset(issue)) => {
                    assert_eq!(
                        format!("{:?}", issue.cause),
                        "Unsupported(ModDeclaration)",
                        "{source}"
                    );
                }
                Err(error) => panic!("{source}: {error:?}"),
            }
        }
        fs::write(&path, &source).unwrap();
        for mode in [
            vec!["run"],
            vec!["check", "--types-full"],
            #[cfg(feature = "cps-experiment")]
            vec!["run", "--experimental-cps"],
        ] {
            let run = mode[0] == "run";
            let experimental = mode.contains(&"--experimental-cps");
            let out = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(mode)
                .arg(&path)
                .output()
                .unwrap();
            if literal {
                let stderr = String::from_utf8_lossy(&out.stderr);
                assert!(!out.status.success() && out.stdout.is_empty(), "{source}");
                assert!(
                    stderr.contains(&format!(
                        ":{start}..{}: RefutableParameter",
                        start + "true".len()
                    )),
                    "{source}: {stderr}"
                );
            } else if experimental && !out.status.success() {
                let stderr = String::from_utf8_lossy(&out.stderr);
                assert!(
                    stderr.contains(
                        "outside the experimental CPS subset (Unsupported(ModDeclaration))"
                    ),
                    "{source}: {stderr}"
                );
                assert!(out.stdout.is_empty(), "{source}");
            } else {
                assert!(out.status.success(), "{source}: {out:?}");
                if run {
                    assert_eq!(out.stdout, b"2\n", "{source}");
                }
            }
        }
    }
}

// The preflight is not a replacement for lowering or type-alias checking.
// Preserve these separately from the accepted tuple and record controls.
#[test]
fn inhabited_witness_leaves_existing_subset_limits_in_place() {
    let cases: Vec<(String, String, String, Option<String>)> = serde_json::from_str(include_str!(
        "fixtures/written-product-formal-deferred.json"
    ))
    .unwrap();
    let lib = Prelude::standard().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("deferred.yu");
    for (source, span, cause, output) in cases {
        let start = source.find(&span).unwrap();
        let range = start..start + span.len();
        let script = lib.compile_script(source.clone().into());
        let inspection = lib.inspect_script(source.clone().into());
        let cps = lib.compile_cps_program_at(source.clone().into(), None);
        if let Some(expected) = &output {
            let (inspected, _) = inspection.unwrap_or_else(|e| panic!("{source}: {e:?}"));
            for executable in [
                script.unwrap_or_else(|e| panic!("{source}: {e:?}")),
                inspected,
            ] {
                let mut stdout = Vec::new();
                executable.run(&mut stdout, 65536).unwrap();
                assert_eq!(&stdout, expected.as_bytes(), "{source}");
            }
            let Err(Error::OutsideSubset(issue)) = cps else {
                panic!("expected the experimental subset limit for {source}");
            };
            assert_eq!(format!("{:?}", issue.cause), cause, "{source}");
            assert_eq!(issue.range, range, "{source}");
        } else {
            let Err(Error::Script(issue)) = cps else {
                panic!("expected the ordinary source diagnostic for {source}");
            };
            for issue in [
                script.err().expect(&source),
                inspection.err().expect(&source),
                issue,
            ] {
                assert_eq!(format!("{:?}", issue.cause), cause, "{source}");
                assert_eq!(issue.range, range, "{source}");
            }
        }
        fs::write(&path, &source).unwrap();
        for mode in [
            vec!["check", "--types-full"],
            vec!["run"],
            #[cfg(feature = "cps-experiment")]
            vec!["run", "--experimental-cps"],
        ] {
            let run = mode[0] == "run";
            let experimental = mode.contains(&"--experimental-cps");
            let out = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(mode)
                .arg(&path)
                .output()
                .unwrap();
            if let Some(expected) = &output
                && !experimental
            {
                assert!(out.status.success(), "{source}: {out:?}");
                if run {
                    assert_eq!(out.stdout, expected.as_bytes(), "{source}");
                }
            } else {
                assert!(
                    !out.status.success() && out.stdout.is_empty(),
                    "{source}: {out:?}"
                );
                let stderr = String::from_utf8_lossy(&out.stderr);
                let message = if output.is_some() {
                    format!("outside the experimental CPS subset ({cause})")
                } else {
                    cause.clone()
                };
                assert!(
                    stderr.contains(&format!(":{start}..{}: {message}", range.end)),
                    "{source}: {stderr}"
                );
            }
        }
    }
}
