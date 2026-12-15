//! §3b.3 / §6.5. Invariant elements can be distinct alternatives of
//! one declaration. Opening a list does not force their payloads.
use super::*;

const NODE: &str = "enum node:
    text str
    paragraph (list node)
";

#[test]
fn typed_remainder_shares_the_enum_center_and_preserves_order() {
    let f = "our middle (xs: list node) =
    case xs:
        [first, ..rest, last] -> rest
        [] -> []
        [_] -> []
";
    for (elements, want) in [
        ("", "[]"),
        ("node::text \"one\"", "[]"),
        (
            "node::text \"a\", node::paragraph [], node::text \"b\", node::text \"c\"",
            "[node::paragraph [], node::text \"b\"]",
        ),
    ] {
        let src = format!("{NODE}{f}middle [{elements}]");
        check(&src, &[("middle", "list (node) -> list (node)")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [want]);
    }
}

#[test]
fn different_owner_or_scalar_is_rejected_before_use() {
    let prelude = Prelude::standard().unwrap();
    let head = format!("{NODE}enum other = text str\nour pass (xs: list node) = xs\n");
    for arg in [
        "other::text \"a\"",
        "node::text \"a\", other::text \"b\"",
        "1",
        "node::text \"a\", 1",
    ] {
        let src = format!("{head}our unused () = pass [{arg}]\n1");
        let issue = prelude.inspect_script(src.clone().into()).err().unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(&src[issue.range], format!("pass [{arg}]"));
    }
    let src = format!("{head}my xs: list node = []\nmy ys: list other = xs\nys");
    let issue = prelude.inspect_script(src.into()).err().unwrap();
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn an_empty_list_does_not_justify_an_incomplete_pattern_matrix() {
    let src = format!("{NODE}my xs: list node = []\ncase xs: [] -> 0");
    let issue = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::NonExhaustiveCase);
}

#[test]
fn a_guard_can_fall_through_to_the_stored_callback() {
    let src = "act ask:
    our get: () -> int
enum node:
    text int
    inject (() -> [ask] node)
    paragraph (list node)
my produce () = node::text (ask::get())
our build () = node::paragraph [node::text 0, node::inject produce, node::text 2]
our middle (xs: list node) =
    case xs:
        [_, x, _] -> x
        _ -> node::text 0
our unpack (n: node) =
    case n:
        node::paragraph xs if false -> node::text 3
        node::paragraph xs -> middle xs
        _ -> n
our force (n: node) =
    case n:
        node::inject f -> f()
        _ -> n
catch force (unpack (build())): ask::get(), k -> k 7";
    check(
        src,
        &[
            ("build", "() -> node"),
            ("middle", "list (node) -> node"),
            ("unpack", "node -> node"),
            ("force", "node -> [ask] node"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["node::text 7"]
    );
}
