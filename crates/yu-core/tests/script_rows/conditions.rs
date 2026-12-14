//! §3.6, §5.9. Evaluation and inference use the same condition boundary.
use super::*;

#[test]
fn optional_guards_have_one_outer_constructor_per_expression() {
    let src = "our before b x = if b: x
our after b x = x if b
our nested a b x = x if a if b
our read b = case before b 7: nil -> 0, just x -> x
before true (1,true)
before false [1]
after true [1,2]
nested false true 4
nested false false 4
nested true true 4
read false
read true";
    check(
        src,
        &[
            ("before", "bool -> 'a -> opt 'a"),
            ("after", "bool -> 'a -> opt 'a"),
            ("nested", "bool -> bool -> 'a -> opt (opt 'a)"),
            ("read", "bool -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "opt::just (1, true)",
            "opt::nil",
            "opt::just [1, 2]",
            "opt::just opt::nil",
            "opt::nil",
            "opt::just opt::just 4",
            "0",
            "7"
        ]
    );
}

#[test]
fn elsif_shares_a_single_fallback_and_takes_the_first_match() {
    let src = "our f x a b = if a: x elsif b: 7
our g x a b = if a: x elsif b: 7 else: 2
f true true true
f true false true
f true false false
g true true true
g true false true
g true false false";
    check(
        src,
        &[
            ("f", "'a -> bool -> bool -> opt ('a | int)"),
            ("g", "'a -> bool -> bool -> ('a | int)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "opt::just true",
            "opt::just 7",
            "opt::nil",
            "true",
            "7",
            "2"
        ]
    );
}

#[test]
fn a_postfix_condition_precedes_the_entire_body_and_skips_later_tests() {
    let src = "my nil = 8
my just v = 5
say: 1 + 2 if true
say: 4 if false
if ({say 1; true}): ({say 2; 7}) elsif ({say 3; true}): 4
if false: builtin::abort \"skipped\"
my f b = sub: {return 2 if b; 5}
f true
f false";
    let code = compile(src);
    for _ in 0..2 {
        let mut writes = Vec::new();
        assert_eq!(
            code.run(&mut writes, 128).unwrap(),
            [
                "opt::just ()",
                "opt::nil",
                "opt::just 7",
                "opt::nil",
                "2",
                "5"
            ]
        );
        assert_eq!(writes, b"3\n1\n2\n");
    }
}

#[test]
fn optional_guards_keep_the_body_row_and_check_every_arm() {
    let src = "act check:
    our go: () -> bool
act other:
    our get: () -> int
our run pred body = body() if pred()
our pick () = other::get() if check::go()
catch pick():
    check::go(), k -> opt::nil
    other::get(), k -> opt::just 4";
    check(
        src,
        &[
            (
                "run",
                "(() -> ['e] bool) -> (() -> ['e1] 'a) -> ['e, 'e1] opt 'a",
            ),
            ("pick", "() -> [check, other] opt int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["opt::nil"]
    );
    for src in [
        "our bad x = x if 1",
        "our bad x = if true: x elsif 4: 0",
        "our bad (x:bool):opt int = if false: x",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}
