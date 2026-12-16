#![cfg(feature = "syntax")]
//! §3.2. A view exposes a canonical split even for concatenated lists.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

fn run(src: &str) -> Vec<String> {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}\n{e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

const SPLIT: &str = r#"enum list_view = other
pub view xs = std::data::list::view_raw xs
pub split xs = case view xs:
    std::data::list::list_view::empty -> ([],[])
    std::data::list::list_view::leaf x -> ([],[x])
    std::data::list::list_view::node(a,b) -> (a,b)
"#;

#[test]
fn one_center_and_a_stable_owner_in_a_shadowing_scope() {
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(SPLIT.into())
        .unwrap();
    for (name, expected) in [
        ("view", "list 'a -> list_view 'a"),
        ("split", "list 'a -> (list 'a, list 'a)"),
    ] {
        assert!(
            types
                .iter()
                .any(|(n, t)| n == name && t.as_deref() == Some(expected)),
            "{types:?}"
        );
    }
    for (xs, expected) in [
        ("[1,2,3]", "([1], [2, 3])"),
        ("[1,2] + [3]", "([1], [2, 3])"),
        ("[1] + [2,3,4]", "([1, 2], [3, 4])"),
    ] {
        assert_eq!(run(&format!("{SPLIT}split ({xs})")), [expected]);
    }
}

#[test]
fn direct_observation_and_explicit_construction() {
    for (xs, expected) in [
        ("[]", "list_view::empty"),
        (r#"["xy"]"#, r#"list_view::leaf "xy""#),
        ("[1,2,3]", "list_view::node [1] [2, 3]"),
        ("[{a:2,},{a:4,}]", "list_view::node [{a: 2}] [{a: 4}]"),
    ] {
        assert_eq!(run(&format!("std::data::list::view_raw {xs}")), [expected]);
    }
    assert_eq!(
        run("std::data::list::list_view::node([1,2],[3])"),
        ["list_view::node [1, 2] [3]"]
    );
}

#[test]
fn recurse_over_nominal_slices_with_nonzero_offsets() {
    assert_eq!(
        run(r#"
enum doc = text str | group (list doc)
my tree (d:doc):str = case d:
    doc::text x -> x
    doc::group xs -> branch xs
my branch (xs:list doc):str = case std::data::list::view_raw xs:
    std::data::list::list_view::empty -> ""
    std::data::list::list_view::leaf x -> tree x
    std::data::list::list_view::node(l,r) -> "(" + branch l + branch r + ")"
tree (doc::group [doc::text "a", doc::text "b", doc::text "c", doc::text "d", doc::text "e"])
"#),
        [r#""((ab)(c(de)))""#]
    );
}

#[test]
fn check_all_arms_before_specialization() {
    let lib = Prelude::standard().unwrap();
    let incomplete = SPLIT
        .split("    std::data::list::list_view::node")
        .next()
        .unwrap();
    let err = lib
        .inspect_script(format!("{incomplete}split [1]").into())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::NonExhaustiveCase), "{err:?}");
    let ill_typed = SPLIT
        .replace("split xs", "split (xs:list str)")
        .replace("([],[x])", "([],[x + 1])");
    assert!(
        lib.inspect_script(format!("{ill_typed}split []").into())
            .is_err()
    );
}
