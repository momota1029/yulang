//! A recursive frame reuses the nominal family and projects the
//! selected payload at runtime. The emitted loop is independent of fuel.
use super::*;

#[test]
fn shared_layout_for_new_nodes_and_back_edges() {
    let source = |n| {
        format!(
            "enum node:
    text int
    nested node
our depth (n:node) acc =
    case n:
        node::text i -> if i == 0: acc else: depth (node::nested (node::text (i - 1))) (acc + 1)
        node::nested child -> depth child acc
depth (node::text {n}) 0"
        )
    };
    let short = compile(&source(1));
    let long = compile(&source(1000));
    assert_eq!(short.control_words(), long.control_words());
    assert_eq!(long.run(&mut Vec::new(), 8192).unwrap(), ["1000"]);
}

#[test]
fn dynamic_input_and_nested_choices_keep_the_chosen_payload() {
    let src = "enum node:
    text int
    nested node
our depth (n:node): int =
    case n:
        node::text i -> i
        node::nested child -> depth child + 1
my choose b = if b: node::text 3 else: node::nested (node::text 5)
depth (choose false)
depth (node::nested (choose true))";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["6", "4"]);
}

#[test]
fn recursive_slices_use_both_offsets_and_preserve_order() {
    let src = r#"enum node:
    text str
    paragraph (list node)
our read (n:node): str =
    case n:
        node::text i -> i
        node::paragraph xs -> collect xs
our collect (xs:list node): str =
    case xs:
        [a, ..inner, z] -> read a + collect inner + read z
        [x] -> read x
        [] -> ""
collect [node::text "a", node::paragraph [], node::paragraph [node::text "b",node::text "c"], node::text "d"]"#;
    check(
        src,
        &[("read", "node -> str"), ("collect", "list (node) -> str")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        [r#""abcd""#]
    );
}

#[test]
fn both_shots_resume_the_same_tree_with_a_private_cursor() {
    let src = "act ask:
    our get: () -> int
enum node:
    text int
    inject (() -> [ask] node)
    paragraph (list node)
our source (): [ask] node = node::text (ask::get())
our total (n:node): [ask] int =
    case n:
        node::text i -> i
        node::inject f -> total (f())
        node::paragraph xs -> count xs
our count (xs:list node): [ask] int =
    case xs:
        [] -> 0
        [x, ..more] -> total x + count more
my tree = node::paragraph [node::text 1,node::paragraph [node::inject source,node::text 3]]
my h (a: [ask] int) = catch a:
    ask::get(), k -> h (k 2) + h (k 5)
    v -> v
h (total tree)";
    check(
        src,
        &[
            ("source", "() -> [ask] node"),
            ("total", "node -> [ask] int"),
            ("count", "list (node) -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 512).unwrap(), ["15"]);
    let bare = src.replace("h (k 2) + h (k 5)", "k 2 + k 5");
    let issue = Prelude::standard()
        .unwrap()
        .inspect_script(bare.into())
        .err()
        .unwrap();
    assert!(matches!(issue.cause, Cause::Unhandled(_)));
}

#[test]
fn reinstall_a_record_in_label_order_after_reordering_and_swapping_fields() {
    let src = "act ask:
    our get: () -> int
struct backend { a: int, b: int }
my h (p:backend) (a:[ask] int) = catch a:
    ask::get(), k -> h (backend { b:p.a, a:p.b }) (k p.a)
    v -> v + p.b
h (backend {a:2,b:7}) (ask::get() + ask::get())";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["16"]);
}

#[test]
fn a_declared_field_grants_its_named_row_on_the_next_crossing_only() {
    for (decl, body, arg) in [
        (
            "enum task = defer (() -> [ask] int)",
            "case t: task::defer f -> catch f(): ask::get(), k -> k 1",
            "task::defer source",
        ),
        (
            "struct task {run: () -> [ask] int}",
            "catch t.run(): ask::get(), k -> k 1",
            "task {run:source}",
        ),
    ] {
        let src = format!(
            "act ask:
    our get: () -> int
{decl}
my source () = ask::get()
our inside (t:task) = {body}
catch inside ({arg}): ask::get(), k -> k 2"
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["1"]);
        // With no resumption the shallow handler removes the only visible key.
        check(&src.replace("-> k 1", "-> 1"), &[("inside", "task -> int")]);
    }
}

#[test]
fn a_field_permission_cannot_cancel_a_previous_hidden_boundary() {
    let src = "act ask:
    our get: () -> int
struct task 'e {run: () -> [ask,'e] int}
my source () = ask::get()
our inside (t:task 'e) = catch t.run(): ask::get(), k -> 1
our relay f = inside (task {run:f})
catch relay source: ask::get(), k -> k 2";
    check(
        src,
        &[
            ("inside", "task 'e -> ['e] int"),
            ("relay", "(() -> ['e] int) -> ['e] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["2"]);
}
