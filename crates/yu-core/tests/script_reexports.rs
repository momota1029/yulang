#![cfg(feature = "syntax")]
//! §§2.2–4. A second path to an existing scheme does not run its initializer.
use std::sync::Arc;
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::Script};

fn check(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}\n{e:?}"))
}

fn reject(src: &str, expected: Cause) {
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .map(|e| e.cause),
        Some(expected),
        "{src}"
    );
}

fn external(s: &Script) -> Vec<&str> {
    s.external_value_schemes()
        .map(|(name, _)| name.as_str())
        .collect()
}

#[test]
fn reexported_projections_share_initialization_but_not_values_or_visibility() {
    let script = check(
        r#"pub mod coords:
    our (d,k) = {say "once"; (10,true)}
    pub use d
    my d = false
pub use coords::k as flag
our use coords::d as dimension
(coords::d,coords::k,dimension,flag)"#,
    );
    assert_eq!(external(&script), ["coords::d", "flag"]);
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 100).unwrap(), ["(10, true, 10, true)"]);
    assert_eq!(out, b"once\n");
    reject(
        "mod a:\n    our (d,k) = (10,4)\n    pub use d as k\na::k",
        Cause::Duplicate("k".into()),
    );
}

#[test]
fn a_forward_reader_waits_for_the_complete_pattern() {
    let script = check(
        r#"mod a:
    pub read() = (h,n,y,original.1.x)
    pub (h as letter, {x:n,y=12}) as original = ("x",{x:33,})
pub use a::letter as l
pub use a::n
(a::read(),l,n)"#,
    );
    assert_eq!(
        script.run(&mut vec![], 100).unwrap(),
        [r#"(("x", 33, 12, 33), "x", 33)"#]
    );
}

#[test]
fn original_and_alias_share_the_declaration_but_have_independent_visibility() {
    for aliases in [
        "our use a::id as echo\npub use a::id as echo",
        "pub use a::id as echo\nour use a::id as echo",
    ] {
        let src = format!(
            "pub mod a:\n    our id x=x\n    pub n=1\n    my n=true\n{aliases}\nour use a::n as count\n(echo 41+count, echo false)"
        );
        let (script, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .unwrap();
        assert_eq!(
            types,
            [
                ("a::id".into(), Some("'a -> 'a".into())),
                ("a::n".into(), Some("int".into())),
                ("echo".into(), Some("'a -> 'a".into())),
                ("count".into(), Some("int".into())),
            ]
        );
        assert_eq!(external(&script), ["a::n", "echo"]);
        assert!(Arc::ptr_eq(&script.schemes()[0].1, &script.schemes()[2].1));
        assert_eq!(script.run(&mut vec![], 100).unwrap(), ["(42, false)"]);
    }
}

#[test]
fn forward_and_diamond_reexports_do_not_add_initializers() {
    let script = check(
        r#"pub use b::answer
pub mod b:
    pub use c::answer
    pub use a::x as answer
mod c:
    our use a::x as answer
mod a:
    pub x = {say "once"; 42}
    my x=false
(answer,b::answer,c::answer,a::x)"#,
    );
    assert_eq!(external(&script), ["answer", "b::answer"]);
    let mut out = vec![];
    assert_eq!(script.run(&mut out, 100).unwrap(), ["(42, 42, 42, 42)"]);
    assert_eq!(out, b"once\n");
}

#[test]
fn cyclic_globs_only_propagate_reachable_origins() {
    let src = "pub mod a:\n    pub x=41\n    pub y=2\n    pub use b::*\npub mod b:\n    pub use a::* without y\n    pub z=1\npub use b::{x as first,z as second}\nfirst+second";
    let script = check(src);
    assert_eq!(
        external(&script),
        ["a::x", "a::y", "a::z", "b::x", "b::z", "first", "second"]
    );
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["42"]);
    reject(&format!("{src}\nb::y"), Cause::Unknown("y".into()));
    reject(
        "mod a:\n    pub use b::f\nmod b:\n    pub use a::f",
        Cause::Unknown("f".into()),
    );
}

#[test]
fn glob_conflicts_are_lazy_and_explicit_aliases_take_priority() {
    let prefix =
        "mod a:\n    pub x=42\nmod b:\n    pub x=2\nmod c:\n    pub use a::*\n    pub use b::*";
    check(prefix);
    reject(&format!("{prefix}\nc::x"), Cause::Ambiguous("x".into()));
    reject(
        &format!("{prefix}\nuse c::*\nx"),
        Cause::Ambiguous("x".into()),
    );
    let explicit = format!("{prefix}\n    pub use a::x");
    assert_eq!(
        check(&format!("{explicit}\nc::x"))
            .run(&mut vec![], 100)
            .unwrap(),
        ["42"]
    );
    reject(
        &format!("{explicit}\n    our use b::x"),
        Cause::Duplicate("x".into()),
    );
    let local = format!("{prefix}\n    pub x=5\nc::x");
    assert_eq!(check(&local).run(&mut vec![], 100).unwrap(), ["5"]);
}

#[test]
fn private_origins_survive_reexport_chains() {
    let src = "pub mod owner:\n    my hidden=42\n    pub mod child:\n        pub use hidden\n    pub mod facade:\n        pub use child::hidden as number\n    pub reveal=facade::number";
    let script = check(&format!("{src}\nowner::reveal"));
    assert_eq!(external(&script), ["owner::reveal"]);
    assert_eq!(script.schemes().len(), 1);
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["42"]);
    reject(
        &format!("{src}\nowner::facade::number"),
        Cause::Unknown("number".into()),
    );
    reject(
        &format!("{src}\nmod sibling:\n    pub use owner::child::hidden"),
        Cause::Unknown("hidden".into()),
    );
}

#[test]
fn bundled_declarations_only_appear_under_explicit_reexports() {
    let src = "use std::stats::mean\nour use mean as average\npub use mean as public_mean\n(average [2.0,4.0],public_mean [4.0,6.0])";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("average".into(), Some("list float -> float".into())),
            ("public_mean".into(), Some("list float -> float".into())),
        ]
    );
    assert_eq!(external(&script), ["public_mean"]);
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["(3.0, 5.0)"]);
}

#[test]
fn library_aliases_retain_the_qualified_scheme_and_calling_convention() {
    let src = "use std::data::list::map\nour use std::data::list::map\npub use std::data::list::map\npub mod ops:\n    pub use std::data::list::map as apply\n    pub use std::control::junction::any as choose\nif ops::choose [false,true]: ops::apply [41] (\\x -> x+1) else: []";
    let script = check(src);
    assert_eq!(external(&script), ["map", "ops::apply", "ops::choose"]);
    assert!(Arc::ptr_eq(&script.schemes()[0].1, &script.schemes()[1].1));
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["[42]"]);
    let script = check("pub use std::data::list::map");
    assert_eq!(external(&script), ["map"]);
}

#[test]
fn reexported_struct_keeps_its_original_owner() {
    let script = check(
        "mod a:\n    pub struct point { x:int }\nmod b:\n    our use a::point as p\nmy f (v:b::p)=v.x\nf (a::point {x:42,})",
    );
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["42"]);
}

#[test]
fn an_unqualified_reexport_can_widen_the_same_name_without_a_second_slot() {
    let script = check("our v=42\npub use v\nour use v\nv");
    assert_eq!(script.schemes().len(), 1);
    assert_eq!(external(&script), ["v"]);
    let script = check(
        "mod a:\n    pub n=41\nuse a::n as local\nour use local as tmp\npub use tmp as answer\nanswer+1",
    );
    assert_eq!(external(&script), ["answer"]);
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["42"]);
}

#[test]
fn implicit_and_forwarded_globs_use_declaration_identity() {
    for visibility in ["", "pub "] {
        let src = format!("mod a:\n    pub any x=x+1\n{visibility}use a::*");
        check(&src);
        reject(&format!("{src}\nany 41"), Cause::Ambiguous("any".into()));
        assert_eq!(
            check(&format!("{src}\nuse a::any\nany 41"))
                .run(&mut vec![], 100)
                .unwrap(),
            ["42"]
        );
    }
    let src = "mod a:\n    pub use std::control::junction::any\nuse a::*\nif any [true]: 1 else: 0";
    assert_eq!(check(src).run(&mut vec![], 100).unwrap(), ["1"]);
}

#[test]
fn a_forward_function_header_beats_the_prelude_in_both_loaders() {
    for prefix in [
        "",
        "mod unrelated:\n    pub v=0\n",
        "mod other:\n    pub any x=false\nuse other::*\n",
    ] {
        let src = format!("{prefix}any 41\nmy any x=x+1\nmy any x=0\nany 41");
        assert_eq!(check(&src).run(&mut vec![], 100).unwrap(), ["42", "0"]);
    }
}

#[test]
fn a_declaration_without_a_keyword_is_visible_in_its_band() {
    let source = |keyword: &str, tail: &str| {
        format!(
            "mod a:
    {keyword}struct point {{ x:int }}
    {keyword}enum side = left | right
    {keyword}type meters = int
    {keyword}act ask:
        our get: () -> int
    {keyword}error bad:
        x
    {keyword}mod inner:
        our n = 4
{tail}"
        )
    };
    for (tail, name, expected) in [
        ("(a::point {x:1,}).x", "point", "1"),
        ("use a::point\n(point {x:1,}).x", "point", "1"),
        ("my d: a::meters = 3\nd", "meters", "3"),
        ("a::inner::n", "inner", "4"),
        (
            "case a::side::left:\n    a::side::left -> 2\n    _ -> 0",
            "side",
            "2",
        ),
        (
            "catch a::ask::get():\n    a::ask::get(), k -> k 5\n    v -> v",
            "ask",
            "5",
        ),
        ("a::bad::wrap: 6", "bad", "result::ok 6"),
    ] {
        for keyword in ["", "our ", "pub "] {
            assert_eq!(
                check(&source(keyword, tail)).run(&mut vec![], 100).unwrap(),
                [expected],
                "{keyword}{tail}"
            );
        }
        reject(&source("my ", tail), Cause::Unknown(name.into()));
    }
}

#[test]
fn the_standard_library_is_a_band_of_its_own() {
    // §2.2. Its `our` names join its own modules and stop there.
    let hidden = "units";
    for source in [
        "use std::stats::numeric::units\n()",
        "use std::stats::numeric::units as whole\n()",
        "use std::stats::numeric::{root, units}\n()",
        "use std::stats::numeric::*\nunits 1.0",
        "std::stats::numeric::units 1.0",
        "mod a:\n    our f x = std::stats::numeric::units x\na::f 1.0",
    ] {
        reject(source, Cause::Unknown(hidden.into()));
    }
    for (source, expected) in [
        ("use std::stats::numeric::root\nroot 4.0", "2.0"),
        ("use std::stats::numeric::*\nroot 4.0", "2.0"),
        ("std::stats::numeric::root 4.0", "2.0"),
        // A caller may reuse the name of a hidden helper.
        (
            "use std::stats::numeric::*\nmy units x = x + 1\nunits 1",
            "2",
        ),
        (
            "use std::stats::numeric::same_length\nsame_length [1] [2]",
            "1",
        ),
        // `fisher_exact` reads an `our` helper of another library module.
        (
            "use std::stats::infer::*\nfisher_exact(1, 0, 0, 1).p_value",
            "1.0",
        ),
    ] {
        assert_eq!(
            check(source).run(&mut vec![], 100_000).unwrap(),
            [expected],
            "{source}"
        );
    }
}
