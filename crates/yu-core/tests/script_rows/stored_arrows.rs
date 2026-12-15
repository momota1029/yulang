//! The row belongs to the function stored by the constructor.
use super::*;

const NODE: &str = "act ask:
    our get: () -> int
enum node:
    number int
    inject (() -> [ask] node)
our force (n: node) =
    case n:
        node::number x -> node::number x
        node::inject f -> f()
our make () = node::number (ask::get())
our build () = node::inject make
";

#[test]
fn storage_and_selection_do_not_invoke_the_callback() {
    for (body, want) in [
        ("case build(): node::inject f -> 42, _ -> 0", "42"),
        (
            "catch force (build()): ask::get(), k -> k 41",
            "node::number 41",
        ),
    ] {
        let src = format!("{NODE}{body}");
        check(
            &src,
            &[
                ("force", "node -> [ask] node"),
                ("make", "() -> [ask] node"),
                ("build", "() -> node"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [want]);
    }
}

#[test]
fn unused_constructor_checks_latent_row_and_nominal_result() {
    for body in ["other::number 1", "node::number (bad::get())", "1"] {
        let src = format!(
            "enum other = number int\nact bad:\n    our get: () -> int\n{}1",
            NODE.replace("node::number (ask::get())", body)
        );
        let issue = Prelude::standard()
            .unwrap()
            .inspect_script(src.clone().into())
            .err()
            .unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(&src[issue.range], "node::inject make");
    }
}

#[test]
fn recursive_walk_keeps_its_dictionary_and_the_row_of_the_injection() {
    check(
        "act mark:
    our note: str -> ()
enum node:
    text str
    inject (() -> [mark] node)
    paragraph (list node)
role Handle 'a:
    our a.handle: (() -> [mark] str) -> str
role Render 'a:
    where 'a: Handle
    our a.render: str -> str
our walk(b: 'b, n: node): [mark] str =
    where 'b: Render
    case n:
        node::text v -> b.render v
        node::inject f -> walk b (f())
        node::paragraph children -> \"p\"
1",
        &[(
            "walk",
            "'a -> node -> [mark] str where 'a: Render, 'a: Handle",
        )],
    );
}
