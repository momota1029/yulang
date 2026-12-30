#![cfg(feature = "syntax")]
//! §§3b.1–2, 6.1. Ordinary role receiver names use the same lexical
//! constructor resolution as additional method parameters.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Prelude, script::cps::Error};

const PREFIX: &str = "// 型 🦋\n";

#[derive(Deserialize)]
struct Case {
    name: String,
    source: String,
    error: Option<String>,
    receiver: Option<String>,
    stdout: Option<String>,
}

impl Case {
    fn range(&self, source: &str) -> std::ops::Range<usize> {
        let name = self.receiver.as_ref().unwrap();
        let start = source.find(&format!("our {name}.peek")).unwrap() + "our ".len();
        start..start + name.len()
    }
}

fn cases() -> Vec<Case> {
    serde_json::from_str(include_str!("fixtures/role-receiver-constructors.json")).unwrap()
}

#[test]
fn constructor_resolution_at_the_receiver_precedes_dictionary_execution() {
    let lib = Prelude::standard().unwrap();
    for case in cases() {
        let source = format!("{PREFIX}{}", case.source);
        if let Some(expected) = &case.error {
            let issue = lib
                .inspect_script(source.clone().into())
                .err()
                .expect(&case.name);
            assert_eq!(&format!("{:?}", issue.cause), expected, "{}", case.name);
            assert_eq!(issue.range, case.range(&source), "{}", case.name);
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
                panic!("{}: expected source diagnostic", case.name);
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
            let direct = lib
                .compile_cps_program_at(source.into(), None)
                .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            assert_eq!(direct.run(65536).unwrap(), output, "{}", case.name);
        }
    }
}

#[test]
fn cli_modes_preserve_visible_and_invisible_constructor_distinctions() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("receiver.yu");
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
                let range = case.range(&source);
                let diagnostic = format!(":{}..{}: {error}", range.start, range.end);
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert!(!result.status.success(), "{}: {mode:?}", case.name);
                assert!(result.stdout.is_empty(), "{}: {mode:?}", case.name);
                assert!(stderr.contains(error), "{}: {mode:?}: {stderr}", case.name);
                if mode[0] == "check" {
                    assert!(
                        stderr.contains(&diagnostic),
                        "{}: {mode:?}: {stderr}",
                        case.name
                    );
                }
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
