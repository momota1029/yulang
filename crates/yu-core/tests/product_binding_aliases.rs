#![cfg(feature = "syntax")]
//! §3b.5–7. Retain the subject when lowering an irrefutable product alias.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Prelude, script::cps::Error};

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
    error: String,
}

fn valid() -> Vec<Valid> {
    serde_json::from_str(include_str!("fixtures/product-binding-aliases.json")).unwrap()
}

fn invalid() -> Vec<Invalid> {
    serde_json::from_str(include_str!(
        "fixtures/product-binding-alias-rejections.json"
    ))
    .unwrap()
}

#[test]
fn product_aliases_keep_the_whole_subject_and_checked_fields() {
    let lib = Prelude::standard().unwrap();
    for case in valid() {
        let expected = case
            .types
            .iter()
            .map(|(name, ty)| (name.clone(), Some(ty.clone())))
            .collect::<Vec<_>>();
        for source in [&case.source, &case.reference] {
            let source = source.as_str().into();
            let (ordinary, types) = lib
                .inspect_script(source)
                .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            assert_eq!(types, expected, "{}", case.name);
            let mut output = Vec::new();
            ordinary.run(&mut output, 65536).unwrap();
            assert_eq!(output, case.stdout.as_bytes(), "{}", case.name);
        }
        let direct = lib
            .compile_cps_program_at(case.source.into(), None)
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
fn an_alias_does_not_remove_the_binding_pattern_checks() {
    let lib = Prelude::standard().unwrap();
    for case in invalid() {
        let issue = lib
            .inspect_script(case.source.clone().into())
            .err()
            .expect(&case.name);
        assert_eq!(format!("{:?}", issue.cause), case.error, "{}", case.name);
        for types in [false, true] {
            assert_eq!(
                lib.check_at(case.source.clone().into(), None, types)
                    .err()
                    .as_ref(),
                Some(&issue),
                "{}",
                case.name
            );
        }
        let Err(Error::Script(register)) = lib.compile_cps_program_at(case.source.into(), None)
        else {
            panic!("{}: expected source diagnostic", case.name);
        };
        assert_eq!(register, issue, "{}", case.name);
    }
}

#[test]
fn checked_registers_and_ordinary_cli_agree_on_product_aliases() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("alias.yu");
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_yuami"))
            .args(args)
            .arg(&file)
            .output()
            .unwrap()
    };
    for case in valid() {
        fs::write(&file, &case.source).unwrap();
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
        fs::write(&file, &case.source).unwrap();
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
            assert!(!result.status.success(), "{}: {mode:?}", case.name);
            assert!(result.stdout.is_empty(), "{}: {mode:?}", case.name);
        }
    }
}
