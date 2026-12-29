#![cfg(feature = "syntax")]
//! §4.6. Quantifiers are owned by one declared field. Neither the
//! enclosing nominal type nor a computed copy acquires them.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude};
use yu_core::recursive::branch::Error;

fn run(src: &str) -> Vec<String> {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}\n{e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

fn issue(src: &str) -> Diagnostic {
    Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"))
}

fn reject_effect(src: &str, name: &str) {
    let e = issue(src);
    assert_eq!(e.cause, Cause::UndeclaredEffect(name.into()), "{src}");
}

fn reject(src: &str) {
    let e = issue(src);
    assert!(
        matches!(
            e.cause,
            Cause::InconsistentTypes | Cause::Branch(Error::Inconsistent)
        ),
        "{src}\n{e:?}"
    );
}

#[test]
fn project_once_or_many_times_at_different_types() {
    for (body, call) in [(r#"\x -> x"#, "p.call"), ("id", "f")] {
        let src = format!(
            r#"
struct poly {{ call: 'a -> 'a }}
my id x=x
my p=poly {{call:{body}}}
my f=p.call
my a:int={call} 1
my b:str={call} "x"
(a,b)"#
        );
        assert_eq!(run(&src), [r#"(1, "x")"#]);
    }
    assert_eq!(
        run(r#"
struct poly { call:'a -> 'a }
pub run (p:poly) = {
    my f=p.call
    my g=f
    my a:int=g 1
    my b:str=g "x"
    (a,b)
}
run (poly {call: \x -> x})"#),
        [r#"(1, "x")"#]
    );
}

#[test]
fn positional_field_aliases_open_field_binders_but_not_owner_parameters() {
    let body = r#"
pub demo(p: poly) = {
    my f = p.0
    my g = f
    my a: int = g 1
    my b: str = g "x"
    (a, b)
}
demo (poly(\x -> x))"#;
    assert_eq!(
        run(&format!("struct poly('a -> 'a)\n{body}")),
        [r#"(1, "x")"#],
    );
    let retained = format!("struct poly 'a ('a)\n{}", body.replace("p: poly", "p"),);
    reject(&retained);
    assert_eq!(
        run(&retained.replace("    my b: str = g \"x\"\n    (a, b)", "    a")),
        ["1"],
    );
}

#[test]
fn check_all_instances_before_any_client_chooses_one() {
    let program = |signature: &str, body: &str| {
        format!(
            r#"
act ask:
    pub get: () -> int
struct poly {{ call: {signature} }}
my fixed x=1
pub unused outer = poly {{call: {body}}}
42"#
        )
    };
    for (signature, body) in [
        ("'a -> 'a", r#"\x -> 1"#),
        ("int -> 'a", "fixed"),
        ("'a -> 'b", r#"\x -> x"#),
        ("'a -> 'a", r#"\x -> x + 1"#),
        ("'a -> 'a", r#"\x -> outer"#),
        ("int -> int", r#"\x -> true"#),
        ("(() -> ['e] 'a) -> ['f] 'a", r#"\f -> f()"#),
    ] {
        reject(&program(signature, body));
    }
    for (signature, body) in [
        ("'a -> 'a", r#"\x -> { ask::get(); x }"#),
        ("int -> ['e] int", r#"\x -> ask::get()"#),
    ] {
        reject_effect(&program(signature, body), "ask");
    }
}

#[test]
fn keep_the_owner_and_weak_captures_shared() {
    for call in ["p.call", "f"] {
        reject(&format!(
            r#"
struct cell 'a {{ call:'a -> 'a }}
my p=cell {{call: \x -> x}}
my f=p.call
my a:int={call} 1
my b:str={call} "x"
(a,b)"#
        ));
    }
    for (decl, stored, alias) in [
        ("poly", "temp", "p.call"),
        ("poly", "id", "id p.call"),
        ("box", "id id", "p.call"),
    ] {
        reject(&format!(
            r#"
struct poly {{call: 'a -> 'a}}
struct box 'a {{call: 'a}}
my id x=x
my temp=id id
my p={decl} {{call:{stored}}}
my f={alias}
my a:int=f 1
my b:str=f "x"
(a,b)"#
        ));
    }
    reject(
        r#"
struct poly 'a {value:'a, call:int -> 'a}
my fixed x=true
pub p=poly {value:42, call:fixed}
pub f=p.call
my a:int=p.value
my b:bool=f 1
(a,b)"#,
    );
}

#[test]
fn independent_binders_and_curried_stages() {
    assert_eq!(
        run(r#"
struct pair { first:'a -> 'b -> 'a, second:'a -> 'a }
my keep x y=x
my p=pair {first:keep, second: \x -> x}
my f=p.first
(f 1 true, f "x" 2, p.second false)"#),
        [r#"(1, "x", false)"#]
    );
}

#[test]
fn a_callback_row_is_fresh_but_the_container_row_is_shared() {
    let src = r#"
act ask:
    pub get: () -> int
act log:
    pub put: int -> ()
struct poly 'e { call: (() -> ['f] 'a) -> ['e,'f] 'a }
pub p=poly {call: \f -> { log::put 1; f() }}
pub f=p.call
pub use_int ()=f (\_ -> ask::get())
pub use_str ()=f (\_ -> "x")
42"#;
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    for (name, expected) in [
        ("p", "poly '[log]"),
        ("f", "(() -> ['e] 'a) -> ['e, log] 'a"),
        ("use_int", "() -> [ask, log] int"),
        ("use_str", "() -> [log] str"),
    ] {
        assert!(
            types
                .iter()
                .any(|(n, t)| n == name && t.as_deref() == Some(expected)),
            "{types:?}"
        );
    }
    reject(&src.replace("['e,'f]", "['e]"));
    reject_effect(&src.replace("['e,'f]", "['f]"), "log");
    assert_eq!(
        run(r#"
act ask:
    pub get: () -> int
struct poly { call: (() -> ['e] 'a) -> ['e] 'a }
pub p=poly {call: \f -> f()}
pub f=p.call
pub use_int ()=f (\_ -> ask::get())
pub use_str ()=f (\_ -> "x")
catch (use_int(),use_str()): ask::get(), k -> k 5"#),
        [r#"(5, "x")"#]
    );
}

#[test]
fn a_user_defined_runner_shares_its_value_slot_across_callback_rows() {
    assert_eq!(
        run(r#"
act ask:
    pub get: () -> int
struct runner 'e 'a { run: ('a -> ['f] 'a) -> ['e, 'f] () }
pub p=runner {run: \f -> { f 1; () }}
pub g=p.run
pub a ()=g (\x -> x)
pub b ()=g (\_ -> ask::get())
catch (a(), b()): ask::get(), k -> k 3"#),
        ["((), ())"]
    );
    reject(
        r#"
struct runner 'a { run: ('a -> ['f] 'a) -> ['f] 'a }
pub p=runner {run: \f -> f 1}
pub g=p.run
pub a () : int=g (\x -> x)
pub b ()=g (\_ -> "x")
(a(),b())"#,
    );
}
