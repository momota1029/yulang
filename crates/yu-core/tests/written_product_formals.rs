#![cfg(feature = "syntax")]
//! A positional argument must be matched in full, even when the
//! function is never invoked. Only a component written as never
//! leaves the other tests without a value to miss.
use std::{fs, process::Command};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

fn negatives() -> Vec<(String, String)> {
    serde_json::from_str(include_str!("fixtures/written-product-formals.json")).unwrap()
}

fn controls() -> Vec<(String, String)> {
    serde_json::from_str(include_str!(
        "fixtures/written-product-formal-controls.json"
    ))
    .unwrap()
}

#[test]
fn closed_product_formals_reject_refutable_leaves() {
    let lib = Prelude::standard().unwrap();
    for (source, leaf) in negatives() {
        let start = source.find(&leaf).unwrap();
        let range = start..start + leaf.len();
        let Err(Error::Script(cps)) = lib.compile_cps_program_at(source.clone().into(), None)
        else {
            panic!("expected the source check to reject {source}");
        };
        for diagnostic in [
            lib.compile_script(source.clone().into())
                .err()
                .expect(&source),
            lib.inspect_script(source.clone().into())
                .err()
                .expect(&source),
            cps,
        ] {
            assert_eq!(
                diagnostic.cause,
                Cause::RefutableParameter,
                "{source}: {diagnostic:?}"
            );
            assert_eq!(diagnostic.range, range, "{source}");
        }
    }
    for (source, expected) in controls() {
        let (script, _) = lib
            .inspect_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let mut stdout = Vec::new();
        script.run(&mut stdout, 65536).unwrap();
        assert_eq!(stdout, expected.as_bytes(), "{source}");
        assert_eq!(
            lib.compile_cps_program_at(source.clone().into(), None)
                .unwrap_or_else(|e| panic!("{source}: {e:?}"))
                .run(65536)
                .unwrap(),
            stdout,
            "{source}"
        );
    }
}

#[test]
fn written_product_formals_match_at_the_cli_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("product.yu");
    for (source, leaf) in negatives() {
        fs::write(&path, &source).unwrap();
        let start = source.find(&leaf).unwrap();
        for mode in [
            vec!["run"],
            vec!["check", "--types-full"],
            #[cfg(feature = "cps-experiment")]
            vec!["run", "--experimental-cps"],
        ] {
            let out = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(mode)
                .arg(&path)
                .output()
                .unwrap();
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{source}: {out:?}"
            );
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(&format!(
                    ":{start}..{}: RefutableParameter",
                    start + leaf.len()
                )),
                "{source}: {stderr}"
            );
        }
    }
    for (source, expected) in controls() {
        fs::write(&path, &source).unwrap();
        for mode in [
            vec!["run"],
            #[cfg(feature = "cps-experiment")]
            vec!["run", "--experimental-cps"],
        ] {
            let out = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(mode)
                .arg(&path)
                .output()
                .unwrap();
            assert!(out.status.success(), "{source}: {out:?}");
            assert_eq!(out.stdout, expected.as_bytes(), "{source}");
        }
    }
}
