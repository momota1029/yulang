#![cfg(feature = "syntax")]
//! §3b.5–7. A checked whole scalar choice is a total binding of
//! the same subject at every alternative.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Prelude, script::cps::Error};

#[derive(Deserialize)]
struct Valid {
    name: String,
    source: String,
    reference: String,
    stdout: String,
    cps_outside_subset: Option<String>,
}

#[derive(Deserialize)]
struct Invalid {
    name: String,
    source: String,
    error: Option<String>,
}

fn valid() -> Vec<Valid> {
    serde_json::from_str(include_str!("fixtures/scalar-choice-bindings.json")).unwrap()
}

fn invalid() -> Vec<Invalid> {
    serde_json::from_str(include_str!(
        "fixtures/scalar-choice-binding-rejections.json"
    ))
    .unwrap()
}

#[test]
fn total_scalar_choices_have_the_ordinary_binding_type_and_value() {
    let lib = Prelude::standard().unwrap();
    for case in valid() {
        let (script, types) = lib
            .inspect_script(case.source.clone().into())
            .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
        let (plain, expected_types) = lib.inspect_script(case.reference.clone().into()).unwrap();
        assert_eq!(types, expected_types, "{}", case.name);
        let mut out = Vec::new();
        script.run(&mut out, 65536).unwrap();
        assert_eq!(out, case.stdout.as_bytes(), "{}", case.name);
        let mut expected = Vec::new();
        plain.run(&mut expected, 65536).unwrap();
        assert_eq!(out, expected, "{}", case.name);
        let machine = lib.compile_cps_program_at(case.source.into(), None);
        if let Some(unsupported) = &case.cps_outside_subset {
            // Module declarations are already outside the explicit CPS
            // subset. The equivalent plain binding must have the same
            // limitation; the source checker and ordinary run still pass.
            for result in [
                machine,
                lib.compile_cps_program_at(case.reference.into(), None),
            ] {
                let Err(Error::OutsideSubset(e)) = result else {
                    panic!("expected the existing subset restriction: {}", case.name);
                };
                assert_eq!(&format!("{:?}", e.cause), unsupported, "{}", case.name);
            }
        } else {
            let machine = machine.unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            assert_eq!(machine.run(65536).unwrap(), out, "{}", case.name);
        }
    }
}

#[test]
fn a_scalar_binding_requires_totality_same_names_and_the_resolved_input_type() {
    let lib = Prelude::standard().unwrap();
    for case in invalid() {
        let error = lib
            .inspect_script(case.source.clone().into())
            .err()
            .expect(&case.name);
        if let Some(cause) = &case.error {
            assert_eq!(&format!("{:?}", error.cause), cause, "{}", case.name);
        }
        assert_eq!(
            lib.compile_script(case.source.clone().into())
                .err()
                .as_ref(),
            Some(&error),
            "{}",
            case.name
        );
        let Err(Error::Script(cps_error)) = lib.compile_cps_program_at(case.source.into(), None)
        else {
            panic!("expected source check to reject {}", case.name);
        };
        assert_eq!(error, cps_error, "{}", case.name);
    }
}

#[test]
fn scalar_bindings_keep_the_full_public_types_and_cli_results() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("choice.yu");
    let reference = dir.path().join("plain.yu");
    let bin = env!("CARGO_BIN_EXE_yuami");
    for case in valid() {
        fs::write(&source, &case.source).unwrap();
        fs::write(&reference, &case.reference).unwrap();
        for (opts, expected) in [
            (&["check", "--types-full"][..], None),
            (&["run"][..], Some(case.stdout.as_bytes())),
        ] {
            let output = Command::new(bin).args(opts).arg(&source).output().unwrap();
            let plain = Command::new(bin)
                .args(opts)
                .arg(&reference)
                .output()
                .unwrap();
            assert!(output.status.success(), "{}: {output:?}", case.name);
            assert!(plain.status.success(), "{}: {plain:?}", case.name);
            assert_eq!(output.stdout, plain.stdout, "{}", case.name);
            if let Some(expected) = expected {
                assert_eq!(output.stdout, expected, "{}", case.name);
            }
        }
    }
}

#[test]
fn bare_names_and_outer_value_aliases_do_not_change_meaning() {
    let lib = Prelude::standard().unwrap();
    for (source, expected) in [
        (
            "my true x=42\nmy false x=3\nsay (true,false,if true: 1 else: 0)",
            "(true, false, 1)\n",
        ),
        (
            "struct user_id { value: int }\ncast (x: user_id): int = x.value\nmy ((x:int) as y)=user_id {value:3}\nsay (x,y.value)",
            "(3, 3)\n",
        ),
        // At a formal boundary, in contrast, both aliases denote the
        // same converted argument of the declared input type.
        (
            "struct user_id { value: int }\ncast (x: user_id): int = x.value\npub f(((x:int) as y))=(x,y)\nsay f(user_id {value:3})",
            "(3, 3)\n",
        ),
        (
            "struct user_id { value: int }\ncast (x: user_id): int = x.value\npub f((((..0 | 1..) as x):int) as y)=(x,y)\nsay f(user_id {value:3})",
            "(3, 3)\n",
        ),
    ] {
        let script = lib.compile_script(source.into()).unwrap();
        let mut out = Vec::new();
        script.run(&mut out, 65536).unwrap();
        assert_eq!(out, expected.as_bytes(), "{source}");
    }
}
