//! §5.9. Guarded case, normal return and operation dispatch close
//! exactly the condition. The selected body and fallback stay outside.
use super::*;
use yu_core::recursive::branch::Error;

const FORMS: [&str; 3] = [
    "case true:\n    _ if TEST -> YES\n    _ -> NO",
    "catch true:\n    _ if TEST -> YES\n    _ -> NO",
    "catch p::get():\n    p::get(),k if TEST -> YES\n    p::get(),k -> NO",
];

fn function(form: &str, param: &str, test: &str, yes: &str, no: &str) -> String {
    let body = form
        .replace("TEST", test)
        .replace("YES", yes)
        .replace("NO", no);
    format!("act p:\n    our get: () -> bool\nour f {param} = {body}")
}

#[test]
fn unused_guards_still_require_a_boolean_result() {
    for form in FORMS {
        let src = function(form, "()", "1", "true", "false");
        let e = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .expect(&src);
        assert!(
            matches!(
                e.cause,
                Cause::InconsistentTypes | Cause::Branch(Error::Inconsistent)
            ),
            "{e:?}"
        );
    }
}

#[test]
fn guard_retries_end_before_the_decision() {
    for form in FORMS {
        let src = function(form, "(x:[junction] bool)", "x", "true", "false");
        check(&src, &[("f", "bool [junction, 'r] -> ['r] bool")]);
        let cases =
            format!("{src}\nf (any [])\nf (all [])\nf (any [false,true])\nf (all [true,false])");
        assert_eq!(
            compile(&cases).run(&mut Vec::new(), 128).unwrap(),
            ["false", "true", "true", "false"]
        );
        for (test, result, bytes) in [
            ("any [1,2,3]", "true", "1\n2\n77\n"),
            ("all [2,3,4]", "false", "2\n3\n99\n"),
        ] {
            let test = format!("({{my b={test};say b;b==2}})");
            let src = function(form, "()", &test, "{say 77;true}", "{say 99;false}");
            check(&src, &[("f", "() -> [out] bool")]);
            let script = compile(&format!("{src}\nf()"));
            for _ in 0..2 {
                let mut out = Vec::new();
                assert_eq!(script.run(&mut out, 128).unwrap(), [result]);
                assert_eq!(out, bytes.as_bytes());
            }
        }
    }
}

#[test]
fn only_visible_requests_in_the_guard_are_removed() {
    for keyword in ["case", "catch"] {
        let src = format!(
            "our f ()={keyword} junction::or():
    true if any [true] -> 7
    _ -> 9
catch f(): junction::or(),k -> k false"
        );
        check(&src, &[("f", "() -> [junction] int")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["9"]);
    }
    for form in FORMS {
        for (param, latent, row, result) in [
            ("g", "'e", "[junction] ", "7"),
            ("(g: () -> [junction] bool)", "'e[junction]", "", "8"),
            ("(g: () -> [_] bool)", "'e[_]", "", "8"),
        ] {
            let f = function(form, param, "g()", "false", "true");
            let src = format!(
                "{f}\nour choose ()=junction::or()\nour via ()=f choose\nif via(): 7 else: 8"
            );
            check(
                &src,
                &[
                    ("f", &format!("(() -> [{latent}] bool) -> ['e] bool")),
                    ("choose", "() -> [junction] bool"),
                    ("via", &format!("() -> {row}bool")),
                ],
            );
            assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [result]);
        }
        for (test, yes, no) in [
            ("any [true]", "junction::or()", "false"),
            ("any []", "false", "junction::or()"),
        ] {
            let f = function(form, "()", test, yes, no);
            let src = format!("{f}\ncatch f(): junction::or(),k -> k false");
            check(&src, &[("f", "() -> [junction] bool")]);
            assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["false"]);
        }
    }
}

#[test]
fn guard_retries_can_resume_the_same_shallow_continuation() {
    let src = "act p:
    our get: () -> bool
our work ()=catch ({my b=p::get();say b;b}):
    p::get(),k if k (any [false,true]) -> {say 77;true}
    p::get(),k -> false";
    check(src, &[("work", "() -> [out, p] bool")]);
    for call in ["work()", "catch work(): junction::or(),k -> k false"] {
        let mut out = Vec::new();
        assert_eq!(
            compile(&format!("{src}\n{call}"))
                .run(&mut out, 128)
                .unwrap(),
            ["true"]
        );
        assert_eq!(out, b"false\ntrue\n77\n");
    }
    let miss = "act p:
    our get: () -> bool
our work ()=catch p::get():
    p::get(),k if any [] -> k false
catch work(): p::get(),k -> k true";
    check(miss, &[("work", "() -> [p] bool")]);
    assert_eq!(compile(miss).run(&mut Vec::new(), 128).unwrap(), ["true"]);
}

#[test]
fn binding_precedes_the_test_and_a_pattern_miss_skips_it() {
    let src = "our f x=case x:
    0 if ({say 99;any [false]}) -> 0
    y if y == any [2,3] -> 1
    _ -> 2
our g x=case x:
    just n if n == any [1,2] -> 3
    just n if all [] -> 4
    _ -> 9
our r v=case v: {x} if any [false,true] -> x, _ -> 2
f 3
f 8
g (just 2)
g (just 4)
g nil
r {x:1,}
r {}";
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        ["1", "2", "3", "4", "9", "1", "2"]
    );
    assert!(out.is_empty());
    check(
        src,
        &[
            ("f", "int -> [out] int"),
            ("g", "opt float -> int"),
            ("r", "{x?: 'a} -> ('a | int)"),
        ],
    );
    let tag = "my f x=case x: :a n if n == any [1,2] -> n, :a m -> 9\nf (:a 2)\nf (:a 4)";
    assert_eq!(compile(tag).run(&mut Vec::new(), 128).unwrap(), ["2", "9"]);
    for src in [
        "our f x=case x: just n if all [] -> n, nil -> 0",
        "our f x=case x: _ if all [] -> 1",
    ] {
        let e = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .expect(src);
        assert_eq!(e.cause, Cause::NonExhaustiveCase);
    }
}
