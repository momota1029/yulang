#![cfg(feature = "syntax")]
//! §3b.1, §6.1: a receiver header does not bind a Boolean literal.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};
use yu_syntax::SyntaxKind;

#[derive(Deserialize)]
struct Case {
    name: String,
    source: String,
    binding: String,
    invalid: String,
    before_call: String,
    types: Vec<(String, String)>,
    stdout: String,
}

fn cases() -> Vec<Case> {
    serde_json::from_str(include_str!(
        "../../../notes/verification/role-receiver-patterns/cases.json"
    ))
    .unwrap()
}

impl Case {
    fn source(&self) -> String {
        format!("// 型 🦋\n{}", self.source)
    }

    fn rejection(&self, receiver: &str, dormant: bool) -> (String, std::ops::Range<usize>) {
        let old = self.source();
        // The body and call remain otherwise valid. For the dormant
        // control, remove all uses of the dictionary, not its definition.
        let base = if dormant {
            old.split_once(&self.before_call).unwrap().0
        } else {
            &old
        };
        let offset = base.find(&self.binding).unwrap() + "our ".len();
        let mut bad = base.replacen(
            &self.binding,
            &self.invalid.replace("RECEIVER", receiver),
            1,
        );
        if dormant {
            bad.push_str("say 2");
        }
        (bad, offset..offset + receiver.len())
    }
}

#[test]
fn method_receiver_names_are_not_boolean_tests() {
    let lib = Prelude::standard().unwrap();
    for case in cases() {
        let src = case.source();
        let (script, types) = lib
            .inspect_script(src.clone().into())
            .unwrap_or_else(|err| panic!("{}: {err:?}", case.name));
        let expected = case
            .types
            .iter()
            .map(|(name, ty)| (name.clone(), Some(ty.clone())))
            .collect::<Vec<_>>();
        assert_eq!(types, expected, "{}", case.name);
        let mut out = Vec::new();
        script.run(&mut out, 65536).unwrap();
        assert_eq!(out, case.stdout.as_bytes(), "{}", case.name);
        let direct = lib.compile_cps_program_at(src.into(), None).unwrap();
        assert_eq!(direct.run(65536).unwrap(), out, "{}", case.name);
        for receiver in ["true", "false"] {
            for dormant in [false, true] {
                let (bad, span) = case.rejection(receiver, dormant);
                let error = lib
                    .inspect_script(bad.clone().into())
                    .err()
                    .expect(&case.name);
                assert_eq!(
                    error.cause,
                    Cause::Unsupported(SyntaxKind::IdentifierPattern),
                    "{}",
                    case.name
                );
                assert_eq!(error.range, span, "{}", case.name);
                assert_eq!(
                    lib.compile_script(bad.clone().into()).err().as_ref(),
                    Some(&error),
                    "{}",
                    case.name
                );
                for types in [false, true] {
                    assert_eq!(
                        lib.check_at(bad.clone().into(), None, types).err().as_ref(),
                        Some(&error),
                        "{}",
                        case.name
                    );
                }
                let Err(Error::Script(direct)) = lib.compile_cps_program_at(bad.into(), None)
                else {
                    panic!("expected rejection: {}", case.name);
                };
                assert_eq!(direct, error, "{}", case.name);
            }
        }
    }
}

#[test]
fn receiver_header_checks_precede_all_execution_modes() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("receiver.yu");
    let cli = |mode: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_yuami"))
            .args(mode)
            .arg(&path)
            .output()
            .unwrap()
    };
    for case in cases() {
        fs::write(&path, case.source()).unwrap();
        let types = case
            .types
            .iter()
            .map(|(name, ty)| format!("{name}: {ty}\n"))
            .collect::<String>();
        for (mode, expected) in [
            (&["check"][..], String::new()),
            (&["check", "--types"][..], types.clone()),
            (&["check", "--types-full"][..], types),
            (&["run"][..], case.stdout.clone()),
            (
                &["run", "--print-roots"][..],
                format!("{}run roots [()]\n", case.stdout),
            ),
            #[cfg(feature = "cps-experiment")]
            (&["run", "--experimental-cps"][..], case.stdout.clone()),
        ] {
            let result = cli(mode);
            assert!(
                result.status.success(),
                "{}: {mode:?}: {result:?}",
                case.name
            );
            assert_eq!(
                result.stdout,
                expected.as_bytes(),
                "{}: {mode:?}",
                case.name
            );
        }
        for receiver in ["true", "false"] {
            for dormant in [false, true] {
                let (bad, span) = case.rejection(receiver, dormant);
                fs::write(&path, bad).unwrap();
                let diagnostic = format!(
                    ":{}..{}: Unsupported(IdentifierPattern)",
                    span.start, span.end
                );
                for mode in [
                    &["check"][..],
                    &["check", "--types"][..],
                    &["check", "--types-full"][..],
                    &["run"][..],
                    &["run", "--print-roots"][..],
                    #[cfg(feature = "cps-experiment")]
                    &["run", "--experimental-cps"][..],
                ] {
                    let result = cli(mode);
                    assert!(
                        !result.status.success() && result.stdout.is_empty(),
                        "{}: {mode:?}: {result:?}",
                        case.name
                    );
                    assert!(
                        String::from_utf8_lossy(&result.stderr).contains(&diagnostic),
                        "{}: {mode:?}: {result:?}",
                        case.name
                    );
                }
            }
        }
    }
}
