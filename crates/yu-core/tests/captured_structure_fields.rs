#![cfg(feature = "syntax")]
//! A lifted declaration's explicitly written nominal layout is still fixed.
use serde::Deserialize;
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

#[derive(Deserialize)]
struct Case {
    name: String,
    source: String,
    missing: Option<bool>,
    types: Option<String>,
    stdout: Option<String>,
}

fn cases() -> impl Iterator<Item = Case> {
    let all: Vec<Case> = serde_json::from_str(include_str!(
        "../../../notes/verification/written-structure-fields/cases.json"
    ))
    .unwrap();
    all.into_iter().filter(|c| c.name.starts_with("captured "))
}

fn source(case: &Case) -> String {
    format!("// 型 🦋\n{}", case.source)
}

#[test]
fn a_captured_written_layout_checks_the_actual_field_before_execution() {
    let lib = Prelude::standard().unwrap();
    for case in cases() {
        let source = source(&case);
        if case.missing.unwrap_or(false) {
            let issue = lib
                .inspect_script(source.clone().into())
                .err()
                .expect(&case.name);
            let start = source.rfind(".missing").unwrap();
            assert_eq!(
                issue.cause,
                Cause::Unknown("missing".into()),
                "{}",
                case.name
            );
            assert_eq!(
                issue.range,
                start..start + ".missing".len(),
                "{}",
                case.name
            );
            assert_eq!(
                lib.compile_script(source.clone().into()).err().as_ref(),
                Some(&issue),
                "{}",
                case.name
            );
            for types in [false, true] {
                let checked = lib.check_at(source.clone().into(), None, types);
                assert_eq!(checked.err().as_ref(), Some(&issue), "{}", case.name);
            }
            let Err(Error::Script(error)) = lib.compile_cps_program_at(source.into(), None) else {
                panic!("expected rejection: {}", case.name);
            };
            assert_eq!(error, issue, "{}", case.name);
        } else {
            let (script, types) = lib
                .inspect_script(source.clone().into())
                .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            let expected = case.types.unwrap();
            let rendered = types
                .iter()
                .map(|(name, ty)| format!("{name}: {}\n", ty.as_deref().unwrap()))
                .collect::<String>();
            assert_eq!(rendered, expected, "{}", case.name);
            assert_eq!(
                lib.check_at(source.clone().into(), None, true).unwrap().1,
                types
            );
            assert!(
                lib.check_at(source.clone().into(), None, false)
                    .unwrap()
                    .1
                    .is_empty()
            );
            let mut output = Vec::new();
            script.run(&mut output, 65536).unwrap();
            assert_eq!(output, case.stdout.unwrap().as_bytes(), "{}", case.name);
            let direct = lib.compile_cps_program_at(source.into(), None).unwrap();
            assert_eq!(direct.run(65536).unwrap(), output, "{}", case.name);
        }
    }
}

#[test]
fn capture_layout_agrees_across_cli_check_and_execution_modes() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("capture.yu");
    for case in cases() {
        let source = source(&case);
        fs::write(&path, &source).unwrap();
        let cli = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(args)
                .arg(&path)
                .output()
                .unwrap()
        };
        let plain = cli(&["check"]);
        let typed = cli(&["check", "--types-full"]);
        let normal = cli(&["run"]);
        let ordinary = cli(&["run", "--print-roots"]);
        #[cfg(feature = "cps-experiment")]
        let cps = cli(&["run", "--experimental-cps"]);
        if case.missing.unwrap_or(false) {
            let start = source.rfind(".missing").unwrap();
            let diagnostic = format!(
                ":{start}..{}: Unknown(\"missing\")",
                start + ".missing".len()
            );
            let stderr = String::from_utf8_lossy(&typed.stderr);
            assert!(stderr.contains(&diagnostic), "{}: {stderr}", case.name);
            let shape =
                "type shape `point` is not compatible with required shape `record {missing}`";
            assert!(stderr.contains(shape), "{}: {stderr}", case.name);
            assert_eq!(plain.stderr, typed.stderr, "{}", case.name);
            for result in [
                &plain,
                &typed,
                &normal,
                &ordinary,
                #[cfg(feature = "cps-experiment")]
                &cps,
            ] {
                assert!(!result.status.success(), "{}: {result:?}", case.name);
                assert!(result.stdout.is_empty(), "{}", case.name);
                assert!(
                    String::from_utf8_lossy(&result.stderr).contains(shape),
                    "{}: {result:?}",
                    case.name
                );
            }
        } else {
            assert!(plain.status.success(), "{}: {plain:?}", case.name);
            assert!(plain.stdout.is_empty(), "{}", case.name);
            assert!(typed.status.success(), "{}: {typed:?}", case.name);
            assert_eq!(
                typed.stdout,
                case.types.unwrap().as_bytes(),
                "{}",
                case.name
            );
            let stdout = case.stdout.unwrap();
            for result in [
                &normal,
                #[cfg(feature = "cps-experiment")]
                &cps,
            ] {
                assert!(result.status.success(), "{}: {result:?}", case.name);
                assert_eq!(result.stdout, stdout.as_bytes(), "{}", case.name);
            }
            assert!(ordinary.status.success(), "{}: {ordinary:?}", case.name);
            assert_eq!(
                ordinary.stdout,
                format!("{stdout}run roots [()]\n").as_bytes(),
                "{}",
                case.name
            );
        }
    }
}
