#![cfg(feature = "syntax")]
//! §3b.7 and §5.2. Check the annotated view of a declared scalar
//! operation payload before running or specializing its handler.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

const PREFIX: &str = "// 型 🦋\n";

#[derive(Deserialize)]
struct Valid {
    name: String,
    source: String,
    reference: String,
    stdout: String,
    types: Vec<(String, String)>,
}

#[derive(Deserialize)]
struct Invalid {
    name: String,
    source: String,
    at: String,
    actual: String,
    required: String,
}

fn valid() -> Vec<Valid> {
    serde_json::from_str(include_str!("fixtures/scalar-operation-annotations.json")).unwrap()
}

fn invalid() -> Vec<Invalid> {
    serde_json::from_str(include_str!(
        "fixtures/scalar-operation-annotation-rejections.json"
    ))
    .unwrap()
}

#[test]
fn a_declared_payload_annotation_changes_only_the_arm_binding() {
    let lib = Prelude::standard().unwrap();
    for case in valid() {
        let source = format!("{PREFIX}{}", case.source);
        let reference = format!("{PREFIX}{}", case.reference);
        let expected = case
            .types
            .iter()
            .map(|(name, ty)| (name.clone(), Some(ty.clone())))
            .collect::<Vec<_>>();
        for text in [&source, &reference] {
            let (script, types) = lib
                .inspect_script(text.as_str().into())
                .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            assert_eq!(types, expected, "{}", case.name);
            let mut output = Vec::new();
            script.run(&mut output, 65536).unwrap();
            assert_eq!(output, case.stdout.as_bytes(), "{}", case.name);
        }
        let direct = lib
            .compile_cps_program_at(source.into(), None)
            .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
        assert_eq!(
            direct.run(65536).unwrap(),
            case.stdout.as_bytes(),
            "{}",
            case.name
        );
    }
}

#[test]
fn an_unused_or_unselected_arm_cannot_hide_an_incompatible_payload_type() {
    let lib = Prelude::standard().unwrap();
    for case in invalid() {
        let source = format!("{PREFIX}{}", case.source);
        let start = source.rfind(&case.at).unwrap();
        let issue = lib
            .inspect_script(source.clone().into())
            .err()
            .expect(&case.name);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{}", case.name);
        assert_eq!(issue.range, start..start + case.at.len(), "{}", case.name);
        let shape = issue.shape.as_ref().expect(&case.name);
        assert_eq!(shape.actual, case.actual, "{}", case.name);
        assert_eq!(shape.required, case.required, "{}", case.name);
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
        let Err(Error::Script(register)) = lib.compile_cps_program_at(source.into(), None) else {
            panic!("{}: expected source diagnostic", case.name);
        };
        assert_eq!(register, issue, "{}", case.name);
    }
}

#[test]
fn cli_checks_and_executors_keep_the_same_typed_payload() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("payload.yu");
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_yuami"))
            .args(args)
            .arg(&file)
            .output()
            .unwrap()
    };
    for case in valid() {
        fs::write(&file, format!("{PREFIX}{}", case.source)).unwrap();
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
            (&["run", "--experimental-cps"][..], case.stdout),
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
    }
    for case in invalid() {
        let source = format!("{PREFIX}{}", case.source);
        fs::write(&file, &source).unwrap();
        let start = source.rfind(&case.at).unwrap();
        let range = format!(":{start}..{}: InconsistentTypes", start + case.at.len());
        let shape = format!(
            "type shape `{}` is not compatible with required shape `{}`",
            case.actual, case.required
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
            let stderr = String::from_utf8_lossy(&result.stderr);
            assert!(!result.status.success(), "{}: {mode:?}", case.name);
            assert!(result.stdout.is_empty(), "{}: {mode:?}", case.name);
            assert!(stderr.contains(&shape), "{}: {mode:?}: {stderr}", case.name);
            if mode[0] == "check" {
                assert!(stderr.contains(&range), "{}: {mode:?}: {stderr}", case.name);
            }
        }
    }
}
