#![cfg(feature = "syntax")]
//! §3b.5–6. Total tuple choices have one lexical interface and use
//! ordinary ordered matching after a single evaluation.
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{Host, cps::Error},
};

#[test]
fn flat_tuple_choices_bind_once_and_commit_the_first_path() {
    let lib = Prelude::standard().unwrap();
    let source = include_str!("fixtures/tuple-choice-bindings.yu");
    let expected = b"90\n1\n2\n1\n3\n8\n9\n5\n7\n8\n9\n100\n6\n7\n4\n(11, (11, 12))\n(12, 12)\n";
    let (script, machine) = lib
        .compile_cps_at(source.into(), None)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let mut out = Vec::new();
    script
        .run_with_host(&mut out, 65536, Host::Preview)
        .unwrap();
    assert_eq!(out, expected);
    assert_eq!(machine.run(65536).unwrap(), expected);
    assert_eq!(
        lib.compile_cps_program_at(source.into(), None)
            .unwrap()
            .run(65536)
            .unwrap(),
        expected
    );
    assert_eq!(machine.observe(65536).unwrap().0, expected);
}

#[test]
fn every_alternative_must_have_the_same_distinct_names() {
    let lib = Prelude::standard().unwrap();
    for (source, expected) in [
        ("my ((x,_) | (_,y)) = (1,2)\n42", Cause::AlternativeBindings),
        (
            "my ((x,_) | (x,x)) = (1,2)\n42",
            Cause::Duplicate("x".into()),
        ),
        (
            "our f ((x,_) | (_,y)) = x\nsay 42",
            Cause::AlternativeBindings,
        ),
        (
            "our f ((x,_) | (x,x)) = x\nsay 42",
            Cause::Duplicate("x".into()),
        ),
        (
            "my f = \\((x,_) | (_,y)) -> x\nsay 42",
            Cause::AlternativeBindings,
        ),
    ] {
        let issue = lib.compile_script(source.into()).err().expect(source);
        assert_eq!(issue.cause, expected, "{source}");
        let Err(Error::Script(issue)) = lib.compile_cps_program_at(source.into(), None) else {
            panic!("expected source error: {source}");
        };
        assert_eq!(issue.cause, expected, "{source}");
    }
}

#[test]
fn flat_tuple_choices_do_not_admit_refutable_or_wrongly_typed_bindings() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "my ((x,0) | (0,x)) = (0,2)\n42",
        "pub f ((x,0) | (0,x)) = x\nsay 3",
        "pub f ((x,_) | (_,x,_)) = x\nsay 3",
        "pub f ((x,_) | (_,y,_)) = x\nsay 3",
        "my ((x,_) | (x,0)) = (1,true)\n42",
        "our f ((x,_) | (x,0)) = x + 0\nsay: f (1,true)",
        "my ((x,_) | (_,x)) = (1,2,3)\n42",
        "my ((x,_) | (_,x,_)) = (1,2)\n42",
    ] {
        assert!(lib.compile_script(source.into()).is_err(), "{source}");
        assert!(
            lib.compile_cps_program_at(source.into(), None).is_err(),
            "{source}"
        );
    }
}

#[test]
fn scalar_literal_tests_do_not_change_bare_boolean_named_declarations() {
    let lib = Prelude::standard().unwrap();
    let source = "my true x=42\nmy false x=3\nsay (true,false,if true: 1 else: 0)";
    let (script, machine) = lib.compile_cps_at(source.into(), None).unwrap();
    let mut out = Vec::new();
    script
        .run_with_host(&mut out, 65536, Host::Preview)
        .unwrap();
    assert_eq!(out, b"(true, false, 1)\n");
    assert_eq!(machine.run(65536).unwrap(), out);
}

#[test]
fn tuple_choice_binders_keep_the_types_and_effects_of_the_original_payloads() {
    let lib = Prelude::standard().unwrap();
    let source = include_str!("fixtures/tuple-choice-payloads.yu");
    let expected = b"5\n4\n(1, 12, 12)\n1\n[3]\n9\n";
    let (script, machine) = lib
        .compile_cps_at(source.into(), None)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let mut out = Vec::new();
    script
        .run_with_host(&mut out, 65536, Host::Preview)
        .unwrap();
    assert_eq!(out, expected);
    assert_eq!(machine.run(65536).unwrap(), expected);
    assert_eq!(
        lib.compile_cps_program_at(source.into(), None)
            .unwrap()
            .run(65536)
            .unwrap(),
        expected
    );
}
