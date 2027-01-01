#![cfg(feature = "syntax")]
//! A strict type group around an ordinary callback changes neither its
//! domain nor the visibility granted at its call boundary.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

#[derive(Deserialize)]
struct Case {
    name: String,
    source: String,
    arrow: String,
    stdout: Option<String>,
    emitted: Option<String>,
    types: Option<Vec<(String, String)>>,
    error: Option<String>,
}

fn cases() -> Vec<Case> {
    serde_json::from_str(include_str!("fixtures/grouped-arrow-formals.json")).unwrap()
}

fn spellings(arrow: &str) -> [String; 3] {
    [
        arrow.to_owned(),
        format!("({arrow})"),
        format!("(({arrow}))"),
    ]
}

#[test]
fn grouped_callback_formals_have_one_domain_and_permission() {
    let lib = Prelude::standard().unwrap();
    for case in cases() {
        for ty in spellings(&case.arrow) {
            let source = case.source.replace("FORMAL", &ty);
            let context = format!("{}: {source}", case.name);
            if let Some(expected) = &case.stdout {
                let (script, types) = lib
                    .inspect_script(source.clone().into())
                    .unwrap_or_else(|e| panic!("{context}: {e:?}"));
                let expected_types: Vec<_> = case
                    .types
                    .as_ref()
                    .unwrap()
                    .iter()
                    .map(|(name, ty)| (name.clone(), Some(ty.clone())))
                    .collect();
                assert_eq!(types, expected_types, "{context}");
                let mut stdout = Vec::new();
                script
                    .run(&mut stdout, 65536)
                    .unwrap_or_else(|e| panic!("{context}: {e:?}"));
                assert_eq!(stdout, expected.as_bytes(), "{context}");
                let p = lib
                    .compile_cps_program_at(source.into(), None)
                    .unwrap_or_else(|e| panic!("{context}: {e:?}"));
                assert_eq!(p.run(65536).unwrap(), stdout, "{context}");
            } else {
                assert_eq!(case.error.as_deref(), Some("InconsistentTypes"));
                let diagnostic = lib
                    .inspect_script(source.clone().into())
                    .err()
                    .expect(&context);
                assert_eq!(diagnostic.cause, Cause::InconsistentTypes, "{context}");
                assert_eq!(
                    lib.compile_script(source.clone().into()).err().as_ref(),
                    Some(&diagnostic),
                    "{context}"
                );
                let Err(Error::Script(cps_error)) = lib.compile_cps_program_at(source.into(), None)
                else {
                    panic!("expected the ordinary check to reject {context}");
                };
                assert_eq!(diagnostic, cps_error, "{context}");
            }
        }
    }
}

#[test]
fn grouped_callback_formals_match_at_the_cli_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("arrow.yu");
    for case in cases() {
        for ty in spellings(&case.arrow) {
            let source = case.source.replace("FORMAL", &ty);
            let context = format!("{}: {source}", case.name);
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
            if let Some(expected) = &case.stdout {
                let expected_types = case
                    .types
                    .as_ref()
                    .unwrap()
                    .iter()
                    .map(|(name, ty)| format!("{name}: {ty}\n"))
                    .collect::<String>();
                assert!(check.status.success(), "{context}: {check:?}");
                assert_eq!(check.stdout, expected_types.as_bytes(), "{context}");
                assert!(run.status.success(), "{context}: {run:?}");
                assert_eq!(run.stdout, expected.as_bytes(), "{context}");
            } else {
                assert!(!check.status.success(), "{context}");
                assert!(
                    String::from_utf8_lossy(&check.stderr).contains("InconsistentTypes"),
                    "{context}: {check:?}"
                );
                assert!(!run.status.success(), "{context}");
                assert_eq!(check.stderr, run.stderr, "{context}");
                // §2.1. An unused named function can fail after the entry
                // has printed. Initializers and demanded calls still run
                // through their earlier check. Neither path hides the error.
                assert!(check.stdout.is_empty(), "{context}");
                assert_eq!(
                    run.stdout,
                    case.emitted.as_deref().unwrap_or_default().as_bytes(),
                    "{context}"
                );
            }
        }
    }
}
