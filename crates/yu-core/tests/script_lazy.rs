#![cfg(feature = "syntax")]
//! §1, §5.1, §6.3. Infer a delayed argument even if no consumer forces it.
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{RunError, Script},
};

fn compile(src: &str, test: bool) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_at(src.into(), None, test)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

#[test]
fn operators_are_applications_of_the_imported_body_to_thunks() {
    let lib = Prelude::load(
        concat!(
            r#"pub lazy prefix(defer) 6.0.0 = \f -> f()
pub lazy infix(first) 1.0.0 1.0.1 = \left -> \right -> left()"#,
            "\n",
            include_str!("../../../lib/std/prelude.yu")
        )
        .into(),
    )
    .unwrap();
    let src = "pub pick x y = defer x first y\npick 42 true\n1 first (builtin::abort \"unused\")";
    let script = lib.compile_script(src.into()).unwrap();
    assert_eq!(script.schemes()[0].1.to_string(), "'a -> any -> 'a");
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["42", "1"]);
}

#[test]
fn comparison_and_formatting_are_obligations_of_the_shared_operand() {
    let source = r#"pub check_same(left: 'a, right: 'a) = left assert_eq right
pub check condition = assert condition
check_same 1 1
check_same "abc" "abc"
check true"#;
    for test in [false, true] {
        let script = compile(source, test);
        assert_eq!(
            script.schemes()[0].1.to_string(),
            "'a -> 'a -> [assertion] () where 'a: Eq, 'a: Debug"
        );
        assert_eq!(script.schemes()[1].1.to_string(), "bool -> [assertion] ()");
        assert_eq!(
            script.run(&mut Vec::new(), 200).unwrap(),
            ["()", "()", "()"]
        );
    }
}

#[test]
fn the_normal_root_drops_checks_and_the_test_root_forces_once_in_order() {
    let src = r#"assert { println "FORCED"; true }
{ println "LEFT"; 1 } assert_eq { println "RIGHT"; 1 }
println "DONE""#;
    for (test, expected) in [(false, "DONE\n"), (true, "FORCED\nLEFT\nRIGHT\nDONE\n")] {
        let mut output = Vec::new();
        compile(src, test).run(&mut output, 100).unwrap();
        assert_eq!(output, expected.as_bytes());
    }
    let failure = compile("1 assert_eq 2", true).run(&mut Vec::new(), 100);
    assert!(matches!(failure,Err(RunError::Abort(msg)) if &*msg=="assertion failed: 1 != 2"));
}

#[test]
fn discarding_an_argument_never_hides_an_invalid_program() {
    for source in [
        "assert 1",
        "1 assert_eq true",
        "my f x = assert x\nf 1",
        "my same x = x assert_eq x\nsame (\\x -> x)",
    ] {
        for test in [false, true] {
            assert_eq!(
                Prelude::standard()
                    .unwrap()
                    .compile_at(source.into(), None, test)
                    .err()
                    .unwrap()
                    .cause,
                Cause::InconsistentTypes,
                "{source}"
            );
        }
    }
    let err = Prelude::standard()
        .unwrap()
        .compile_script("assert missing".into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Unknown("missing".into()));
}

#[test]
fn forcing_the_assertion_argument_would_export_its_local_row() {
    let src = r#"my h(a:[assertion] _) = catch a:
    assertion::assert f, k -> k (if f(): () else: builtin::abort "caught")
h (assert false)"#;
    for test in [false, true] {
        let err = Prelude::standard()
            .unwrap()
            .compile_at(src.into(), None, test)
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn an_explicit_handler_precedes_the_root_and_local_homonyms_stay_local() {
    let src = r#"my h(a:[assertion] _) = catch a:
    assertion::assert _, _ -> builtin::abort "caught"
h (assert false)"#;
    for test in [false, true] {
        assert!(
            matches!(compile(src,test).run(&mut Vec::new(),100),Err(RunError::Abort(msg)) if &*msg=="caught")
        );
    }
    let src = "act assertion:\n    our ping: () -> ()\nmy x=1\nassert true";
    assert_eq!(
        compile(src, false).run(&mut Vec::new(), 100).unwrap(),
        ["()"]
    );
}
