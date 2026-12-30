#![cfg(feature = "syntax")]
//! §§4.6, 5.5. Written field callback rows resolve family names at the
//! declaration even when the structure is unused. Their argument counts
//! must agree with the family declaration.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

const PREFIX: &str = "// 型 🦋\n";

#[derive(Deserialize)]
struct Case {
    name: String,
    source: String,
    error: Option<String>,
    span: Option<String>,
    cause: Option<String>,
    stdout: Option<String>,
    cps_outside_subset: Option<String>,
}

fn cases() -> Vec<Case> {
    serde_json::from_str(include_str!("fixtures/structure-field-effect-names.json")).unwrap()
}

#[test]
fn field_effect_names_resolve_before_checking_or_executing_the_body() {
    let lib = Prelude::standard().unwrap();
    for case in cases() {
        let source = format!("{PREFIX}{}", case.source);
        if let Some(span) = case.span {
            let start = source.rfind(&span).unwrap();
            let issue = lib
                .inspect_script(source.clone().into())
                .err()
                .expect(&case.name);
            assert_eq!(
                issue.cause,
                case.cause
                    .clone()
                    .map(Cause::Unknown)
                    .unwrap_or(Cause::Unsupported(yu_syntax::SyntaxKind::TypeExpression)),
                "{}",
                case.name
            );
            assert_eq!(issue.range, start..start + span.len(), "{}", case.name);
            for types in [false, true] {
                assert_eq!(
                    lib.check_at(source.clone().into(), None, types)
                        .err()
                        .as_ref(),
                    Some(&issue),
                    "{}",
                    case.name
                );
            }
            assert_eq!(
                lib.compile_script(source.clone().into()).err().as_ref(),
                Some(&issue),
                "{}",
                case.name
            );
            let Err(Error::Script(register)) = lib.compile_cps_program_at(source.into(), None)
            else {
                panic!("{}: expected declaration diagnostic", case.name);
            };
            assert_eq!(register, issue, "{}", case.name);
        } else {
            let (script, types) = lib
                .inspect_script(source.clone().into())
                .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            assert!(types.is_empty(), "{}", case.name);
            let mut output = Vec::new();
            script.run(&mut output, 65536).unwrap();
            assert_eq!(
                output,
                case.stdout.as_ref().unwrap().as_bytes(),
                "{}",
                case.name
            );
            let direct = lib.compile_cps_program_at(source.into(), None);
            if let Some(unsupported) = &case.cps_outside_subset {
                // Lexical modules pass ordinary checking and execution.
                // Explicit CPS retains its existing module restriction.
                let Err(Error::OutsideSubset(e)) = direct else {
                    panic!("expected the existing subset restriction: {}", case.name);
                };
                assert_eq!(&format!("{:?}", e.cause), unsupported, "{}", case.name);
            } else {
                let direct = direct.unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
                assert_eq!(direct.run(65536).unwrap(), output, "{}", case.name);
            }
        }
    }
}

#[test]
fn cli_checker_and_executors_share_effect_family_name_resolution() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("generic.yu");
    for case in cases() {
        let source = format!("{PREFIX}{}", case.source);
        fs::write(&file, &source).unwrap();
        for mode in [
            &["check"][..],
            &["check", "--types"][..],
            &["check", "--types-full"][..],
            &["run"][..],
            &["run", "--print-roots"][..],
            #[cfg(feature = "cps-experiment")]
            &["run", "--experimental-cps"][..],
        ] {
            let result = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(mode)
                .arg(&file)
                .output()
                .unwrap();
            if let Some(error) = &case.error {
                let span = case.span.as_ref().unwrap();
                let start = source.rfind(span).unwrap();
                let range = format!(":{start}..{}: {error}", start + span.len());
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert!(!result.status.success(), "{}: {mode:?}", case.name);
                assert!(result.stdout.is_empty(), "{}: {mode:?}", case.name);
                assert!(stderr.contains(error), "{}: {mode:?}: {stderr}", case.name);
                if mode[0] == "check" {
                    assert!(stderr.contains(&range), "{}: {mode:?}: {stderr}", case.name);
                }
            } else if mode == ["run", "--experimental-cps"]
                && let Some(unsupported) = &case.cps_outside_subset
            {
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert!(!result.status.success(), "{}: {mode:?}", case.name);
                assert!(result.stdout.is_empty(), "{}: {mode:?}", case.name);
                assert!(
                    stderr.contains(unsupported),
                    "{}: {mode:?}: {stderr}",
                    case.name
                );
            } else {
                assert!(
                    result.status.success(),
                    "{}: {mode:?}: {result:?}",
                    case.name
                );
                let stdout = case.stdout.as_ref().unwrap();
                let expected = match mode {
                    ["check", ..] => String::new(),
                    ["run", "--print-roots"] => format!("{stdout}run roots [()]\n"),
                    _ => stdout.clone(),
                };
                assert_eq!(
                    result.stdout,
                    expected.as_bytes(),
                    "{}: {mode:?}",
                    case.name
                );
            }
        }
    }
}
