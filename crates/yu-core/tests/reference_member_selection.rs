#![cfg(feature = "syntax")]
//! A reference cannot acquire extra structural fields by inference;
//! its actual nominal identity and the available methods decide selection.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

#[derive(Deserialize)]
struct Case {
    name: String,
    source: String,
    stdout: Option<String>,
    emitted: Option<String>,
    types: Option<Vec<(String, String)>>,
    error: Option<String>,
    span: Option<String>,
    ordinary_only: Option<bool>,
}

fn cases() -> Vec<Case> {
    serde_json::from_str(include_str!("fixtures/reference-member-selection.json")).unwrap()
}

#[test]
fn exact_reference_member_selection_in_both_machines() {
    let lib = Prelude::standard().unwrap();
    for case in cases() {
        let source = case.source;
        if let Some(expected) = case.stdout {
            let (script, types) = lib
                .inspect_script(source.clone().into())
                .unwrap_or_else(|e| panic!("{}: {source}: {e:?}", case.name));
            let expected_types: Vec<_> = case
                .types
                .unwrap()
                .into_iter()
                .map(|(name, ty)| (name, Some(ty)))
                .collect();
            assert_eq!(types, expected_types, "{source}");
            let mut stdout = Vec::new();
            script.run(&mut stdout, 65536).unwrap();
            assert_eq!(stdout, expected.as_bytes(), "{source}");
            if !case.ordinary_only.unwrap_or(false) {
                let p = lib
                    .compile_cps_program_at(source.clone().into(), None)
                    .unwrap_or_else(|e| panic!("{source}: {e:?}"));
                assert_eq!(p.run(65536).unwrap(), stdout, "{source}");
            }
        } else {
            let cause = match case.error.as_deref() {
                Some("Unknown(\"missing\")") => Cause::Unknown("missing".into()),
                Some("Unknown(\"R\")") => Cause::Unknown("R".into()),
                other => panic!("{other:?}"),
            };
            let span = case.span.unwrap();
            let start = source.rfind(&span).unwrap();
            let diagnostic = lib
                .inspect_script(source.clone().into())
                .err()
                .expect(&source);
            assert_eq!(diagnostic.cause, cause, "{source}: {diagnostic:?}");
            assert_eq!(diagnostic.range, start..start + span.len(), "{source}");
            assert_eq!(
                lib.compile_script(source.clone().into()).err().as_ref(),
                Some(&diagnostic),
                "{source}"
            );
            let Err(Error::Script(error)) = lib.compile_cps_program_at(source.clone().into(), None)
            else {
                panic!("expected rejection: {source}");
            };
            assert_eq!(error, diagnostic, "{source}");
        }
    }
}

#[test]
fn exact_reference_member_selection_at_cli_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("reference.yu");
    for case in cases() {
        let source = case.source;
        fs::write(&path, &source).unwrap();
        let check = Command::new(env!("CARGO_BIN_EXE_yuami"))
            .args(["check", "--types-full"])
            .arg(&path)
            .output()
            .unwrap();
        let run = Command::new(env!("CARGO_BIN_EXE_yuami"))
            .arg("run")
            .arg(&path)
            .output()
            .unwrap();
        if let Some(expected) = case.stdout {
            let types: String = case
                .types
                .unwrap()
                .into_iter()
                .map(|(name, ty)| format!("{name}: {ty}\n"))
                .collect();
            assert!(check.status.success(), "{source}: {check:?}");
            assert_eq!(check.stdout, types.as_bytes(), "{source}");
            assert!(run.status.success(), "{source}: {run:?}");
            assert_eq!(run.stdout, expected.as_bytes(), "{source}");
        } else {
            let span = case.span.unwrap();
            let start = source.rfind(&span).unwrap();
            let diagnostic = format!(":{start}..{}: {}", start + span.len(), case.error.unwrap());
            assert!(!check.status.success(), "{source}");
            assert!(
                String::from_utf8_lossy(&check.stderr).contains(&diagnostic),
                "{source}: {check:?}"
            );
            assert!(!run.status.success(), "{source}");
            assert_eq!(check.stderr, run.stderr, "{source}");
            // An unused function can fail after a preceding output.
            // The full check still reports precisely the same error.
            assert!(check.stdout.is_empty(), "{source}");
            assert_eq!(
                run.stdout,
                case.emitted.unwrap_or_default().as_bytes(),
                "{source}"
            );
        }
    }
}
