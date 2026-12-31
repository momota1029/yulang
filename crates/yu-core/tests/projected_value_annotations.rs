#![cfg(feature = "syntax")]
//! §3b.7 and §4.1–2. Global projections must use the checked
//! representation of the whole initializer, just like local bindings.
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
    serde_json::from_str(include_str!("fixtures/projected-value-annotations.json")).unwrap()
}

fn invalid() -> Vec<Invalid> {
    serde_json::from_str(include_str!(
        "fixtures/projected-value-annotation-rejections.json"
    ))
    .unwrap()
}

#[test]
fn a_global_projection_reads_the_annotated_value_not_the_raw_initializer() {
    let lib = Prelude::standard().unwrap();
    for case in valid() {
        let (script, types) = lib
            .inspect_script(case.source.clone().into())
            .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
        let expected = case
            .types
            .iter()
            .map(|(name, ty)| (name.clone(), Some(ty.clone())))
            .collect::<Vec<_>>();
        assert_eq!(types, expected, "{}", case.name);
        let (reference, reference_types) = lib.inspect_script(case.reference.into()).unwrap();
        assert_eq!(reference_types, expected, "{}", case.name);

        let mut ordinary = Vec::new();
        script.run(&mut ordinary, 65536).unwrap();
        assert_eq!(ordinary, case.stdout.as_bytes(), "{}", case.name);
        let mut equivalent = Vec::new();
        reference.run(&mut equivalent, 65536).unwrap();
        assert_eq!(ordinary, equivalent, "{}", case.name);

        let (ordinary_image, machine) = lib
            .compile_cps_at(case.source.clone().into(), None)
            .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
        let mut observed = Vec::new();
        ordinary_image.run(&mut observed, 65536).unwrap();
        assert_eq!(ordinary, observed, "{}", case.name);
        assert_eq!(machine.run(65536).unwrap(), ordinary, "{}", case.name);
        let direct = lib
            .compile_cps_program_at(case.source.into(), None)
            .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
        assert_eq!(direct.run(65536).unwrap(), ordinary, "{}", case.name);
    }
}

#[test]
fn a_projection_cannot_skip_an_invalid_annotation() {
    let lib = Prelude::standard().unwrap();
    for case in invalid() {
        let issue = lib
            .inspect_script(case.source.clone().into())
            .err()
            .expect(&case.name);
        assert_eq!(format!("{:?}", issue.cause), case.error, "{}", case.name);
        assert_eq!(
            lib.compile_script(case.source.clone().into())
                .err()
                .as_ref(),
            Some(&issue),
            "{}",
            case.name
        );
        let Err(Error::Script(register_issue)) =
            lib.compile_cps_program_at(case.source.into(), None)
        else {
            panic!("expected source check to reject {}", case.name);
        };
        assert_eq!(issue, register_issue, "{}", case.name);
    }
}

#[test]
fn normal_cli_registers_and_ordinary_image_agree_on_global_projections() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("projection.yu");
    let bin = env!("CARGO_BIN_EXE_yuami");
    for case in valid() {
        fs::write(&file, &case.source).unwrap();
        let check = Command::new(bin).arg("check").arg(&file).output().unwrap();
        assert!(check.status.success(), "{}: {check:?}", case.name);
        assert!(check.stdout.is_empty(), "{}", case.name);
        let types = Command::new(bin)
            .args(["check", "--types-full"])
            .arg(&file)
            .output()
            .unwrap();
        let expected_types = case
            .types
            .iter()
            .map(|(name, ty)| format!("{name}: {ty}\n"))
            .collect::<String>();
        assert!(types.status.success(), "{}: {types:?}", case.name);
        assert_eq!(types.stdout, expected_types.as_bytes(), "{}", case.name);
        let short = Command::new(bin)
            .args(["check", "--types"])
            .arg(&file)
            .output()
            .unwrap();
        assert!(short.status.success(), "{}: {short:?}", case.name);
        assert_eq!(short.stdout, expected_types.as_bytes(), "{}", case.name);

        let nominal = Command::new(bin).arg("run").arg(&file).output().unwrap();
        assert!(nominal.status.success(), "{}: {nominal:?}", case.name);
        assert_eq!(nominal.stdout, case.stdout.as_bytes(), "{}", case.name);

        // --print-roots requires the ordinary image rather than the
        // register selector. All these programs have exactly one root.
        let ordinary = Command::new(bin)
            .args(["run", "--print-roots"])
            .arg(&file)
            .output()
            .unwrap();
        assert!(ordinary.status.success(), "{}: {ordinary:?}", case.name);
        let expected = format!("{}run roots [()]\n", case.stdout);
        assert_eq!(ordinary.stdout, expected.as_bytes(), "{}", case.name);

        #[cfg(feature = "cps-experiment")]
        {
            let registers = Command::new(bin)
                .args(["run", "--experimental-cps"])
                .arg(&file)
                .output()
                .unwrap();
            assert!(registers.status.success(), "{}: {registers:?}", case.name);
            assert_eq!(registers.stdout, nominal.stdout, "{}", case.name);
        }
    }
    for case in invalid() {
        fs::write(&file, &case.source).unwrap();
        for args in [
            &["check"][..],
            &["check", "--types"][..],
            &["check", "--types-full"][..],
            &["run"][..],
            &["run", "--print-roots"][..],
        ] {
            let result = Command::new(bin).args(args).arg(&file).output().unwrap();
            assert!(!result.status.success(), "{}: {args:?}", case.name);
            assert!(result.stdout.is_empty(), "{}: {args:?}", case.name);
        }
        #[cfg(feature = "cps-experiment")]
        {
            let result = Command::new(bin)
                .args(["run", "--experimental-cps"])
                .arg(&file)
                .output()
                .unwrap();
            assert!(!result.status.success(), "{}: {result:?}", case.name);
            assert!(result.stdout.is_empty(), "{}", case.name);
        }
    }
}
