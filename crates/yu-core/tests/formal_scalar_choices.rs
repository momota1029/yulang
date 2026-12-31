#![cfg(feature = "syntax")]
//! An unused function is not exempt from the coverage obligation of
//! its written scalar input type.
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

#[test]
fn dormant_scalar_choices_cover_the_whole_written_domain() {
    let cases: Vec<(String, String, String)> =
        serde_json::from_str(include_str!("fixtures/formal-scalar-choices.json")).unwrap();
    let lib = Prelude::standard().unwrap();
    for (source, choice, diagnostic) in cases {
        let expected = match diagnostic.as_str() {
            "RefutableParameter" => Cause::RefutableParameter,
            "InconsistentTypes" => Cause::InconsistentTypes,
            _ => panic!("{diagnostic}"),
        };
        let errors = [
            lib.compile_script(source.clone().into()).err(),
            lib.inspect_script(source.clone().into()).err(),
        ];
        for error in errors {
            let error = error.expect(&source);
            assert_eq!(error.cause, expected, "{source}: {error:?}");
            assert!(source[error.range].contains(choice.as_str()), "{source}");
        }
        let Err(Error::Script(error)) = lib.compile_cps_program_at(source.clone().into(), None)
        else {
            panic!("expected the source check to reject {source}");
        };
        assert_eq!(error.cause, expected, "{source}: {error:?}");
        assert!(source[error.range].contains(choice.as_str()), "{source}");
    }
}

#[test]
fn coverage_respects_gaps_order_and_the_written_scope() {
    let lib = Prelude::standard().unwrap();
    let controls: Vec<String> =
        serde_json::from_str(include_str!("fixtures/formal-scalar-choice-controls.json")).unwrap();
    for source in controls {
        let script = lib
            .compile_script(source.clone().into())
            .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        let mut out = Vec::new();
        script.run(&mut out, 100).unwrap();
        assert_eq!(out, b"3\n", "{source}");
    }
}
