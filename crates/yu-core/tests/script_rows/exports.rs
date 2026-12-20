//! §§2.1, 4.2, 7.1. The same declaration schemes feed inspection
//! and subsequent uses, including initializers in companion modules.
use super::*;

#[test]
fn a_value_and_a_function_result_keep_the_same_nominal_head() {
    let src = "struct point { x:int, y:int }
mod point:
    pub origin = point {x:0,y:0}
our origin = point::origin
our read () = origin";
    check(
        src,
        &[
            ("point::origin", "point"),
            ("origin", "point"),
            ("read", "() -> point"),
        ],
    );
    check(
        "struct wrap 'a {x:'a}
our w = wrap {x:42}
our read () = w",
        &[("w", "wrap int"), ("read", "() -> wrap int")],
    );
}

#[test]
fn declarations_publish_the_checked_binding_before_specialization() {
    let src = "our n = 3
our use_n () = n
my n = true
our second () = n
our wider:float = 3
our both = if true: 1 else: false
our read () = both
our (x,y) = (wider,n)";
    check(
        src,
        &[
            ("n", "int"),
            ("use_n", "() -> int"),
            ("second", "() -> bool"),
            ("wider", "float"),
            ("both", "int | bool"),
            ("read", "() -> int | bool"),
            ("x", "float"),
            ("y", "bool"),
        ],
    );
}

#[test]
fn declared_cast_at_a_value_boundary_keeps_source_and_target_distinct() {
    check(
        "struct user_id { raw: int }
cast(x: user_id): int = x.raw
cast(x: int): user_id = user_id { raw: x }
our id: user_id = 7
our raw: int = id
our read () = id
",
        &[("id", "user_id"), ("raw", "int"), ("read", "() -> user_id")],
    );
}

#[test]
fn shared_centers_reach_aliases_and_already_checked_consumers() {
    check(
        "our z = [1]
our w = z
our first () = z[0]
my f:list float = w",
        &[
            ("z", "array float"),
            ("w", "array float"),
            ("first", "() -> float"),
        ],
    );
    check(
        "our a = []
our b = a
our n:list int = b
our t:list str = b",
        &[
            ("a", "array 'a"),
            ("b", "array 'a"),
            ("n", "list int"),
            ("t", "list str"),
        ],
    );
    let p = Prelude::standard().unwrap();
    for src in [
        "our z = [1]\nour w = z\nour i:list int = z\nour j:list float = w",
        "our ls () = []\nour w = ls ()\nour i:list int = w\nour j:list str = w",
        "struct user_id { raw: int }\nour n:user_id = 7",
    ] {
        assert!(p.inspect_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn lambda_schemes_feed_both_the_public_record_and_calls() {
    check(
        r#"our f = \x -> x
our flag = f true
our n = f 3
our r = {x:4,y:f}"#,
        &[
            ("f", "'a -> 'a"),
            ("flag", "bool"),
            ("n", "int"),
            ("r", "{x: int, y: 'a -> 'a}"),
        ],
    );
}

#[test]
fn even_an_unused_cast_must_have_the_declared_result_and_an_empty_row() {
    let prelude = Prelude::standard().unwrap();
    let prefix = "struct user_id { raw:int }
act ask:
    our get: () -> int
cast(x:user_id): int = ";
    for body in ["true", "ask::get()"] {
        let error = prelude
            .inspect_script(format!("{prefix}{body}").into())
            .err()
            .unwrap();
        assert_eq!(error.cause, Cause::InconsistentTypes);
    }
    assert!(
        prelude
            .inspect_script(format!("{prefix}catch ask::get(): ask::get(), k -> 42").into())
            .is_ok()
    );
}

#[test]
fn struct_methods_use_the_receivers_declared_columns() {
    check(
        r#"struct point {x:int,y:int} with:
    our p.norm2 = p.x * p.x + p.y * p.y
struct wrap 'a {x:'a} with:
    our p.value = p.x
our distance () = point {x:3,y:4} .norm2
our take x = (wrap {x:x,}).value
our n () = take 1
our s () = take "hi""#,
        &[
            ("distance", "() -> int"),
            ("take", "'a -> 'a"),
            ("n", "() -> int"),
            ("s", "() -> str"),
        ],
    );
}

#[test]
fn a_selected_method_closes_a_recursive_component_and_propagates_its_effects() {
    check(
        "act ask:
    our get: () -> int
struct point {x:int} with:
    our p.choose n = if n == 0: p.x + ask::get() else: visit (n-1)
our visit (n:int) = (point {x:42,}).choose n",
        &[("visit", "int -> [ask] int")],
    );
}
