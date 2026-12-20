//! §4.7 and §5.4. Only the binding is shared, never a type's shape.
use super::*;
use yu_core::recursive::branch::Error;

const TWO: &str = "act a:
    our get: () -> int
act b:
    our get: () -> int
my ra ()=a::get()
my rb ()=b::get()
my id x=x
my p=id id
my q=p
";

#[test]
fn latent_rows_follow_aliases_and_fields_across_components() {
    let calls = "our f ()=(p {u:ra,}).u ()
our g ()=(q {u:rb,}).u ()
(catch f (): a::get(), k -> k 3, catch g (): b::get(), k -> k 4)";
    let shared = format!("{TWO}{calls}");
    for (src, left, right) in [
        (shared.clone(), "a, b", "a, b"),
        (shared.replace("q=p", "q=id id"), "a", "b"),
    ] {
        check(
            &src,
            &[
                ("f", &format!("() -> [{left}] int")),
                ("g", &format!("() -> [{right}] int")),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["(3, 4)"]);
    }
}

#[test]
fn a_later_use_refines_an_earlier_wrapper_even_without_execution() {
    let src = format!(
        "{TWO}our via g=(p g) ()
our f ()=via ra
our g ()=q rb ()"
    );
    check(
        &src,
        &[
            ("via", "(() -> ['e] 'a) -> ['e, a, b] ('a | int)"),
            ("f", "() -> [a, b] int"),
            ("g", "() -> [a, b] int"),
        ],
    );
}

#[test]
fn shared_handler_arguments_distinguish_bare_resume_from_reinstallation() {
    for (resume, row) in [("k 4", "a, b"), ("h(k 4)", "b")] {
        let src = format!(
            "{TWO}my h(x:[a] _) = catch x: a::get(), k -> {resume}
our f ()=p h (a::get())
our g ()=q h (b::get())
(f (),catch g (): b::get(), k -> k 5)"
        );
        let ty = format!("() -> [{row}] int");
        check(&src, &[("f", &ty), ("g", &ty)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["(4, 5)"]);
    }
}

#[test]
fn visible_lower_bounds_and_latent_rows_share_the_same_address() {
    let src = format!(
        "{TWO}our f ()=p ra ()
our g ()=q (\\x->true) ()
(catch f (): a::get(), k -> k 3, g ())"
    );
    let ty = "() -> [a] int | bool";
    check(&src, &[("f", ty), ("g", ty)]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["(3, true)"]
    );
}

#[test]
fn callback_ports_respect_earlier_caps_in_both_orders() {
    let a = "our f ()=if p (\\x -> x) true: 1 else: 0";
    let b = "our g ()=q (\\x -> x) 5";
    for (x, y) in [(a, b), (b, a)] {
        let src = format!("{TWO}{x}\n{y}");
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::Branch(Error::Inconsistent));
    }
}

#[test]
fn record_width_is_computed_after_all_uses() {
    let src = format!(
        "{TWO}our f ()=p {{u:ra,}}
our g ()=q {{v:rb,}}"
    );
    check(&src, &[("f", "() -> {}"), ("g", "() -> {}")]);
    let ty = "() -> {u: () -> [a, b] int}";
    check(&src.replace("v:rb", "u:rb"), &[("f", ty), ("g", ty)]);
    let missing = src.replace("p {u:ra,}", "(p {u:ra,}).u ()");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(missing.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Branch(Error::Inconsistent));
}

#[test]
fn weak_structure_preserves_positions_centers_and_enum_payloads() {
    for (x, y, ty) in [
        ("(1,true)", "(false,false)", "() -> (int | bool, bool)"),
        ("[[1]]", "[[true]]", "() -> array (array (int | bool))"),
    ] {
        let src = format!("{TWO}our f ()=p {x}\nour g ()=q {y}");
        check(&src, &[("f", ty), ("g", ty)]);
    }
    let src = "my id x=x
our p=id id
our f ()=p opt::nil
our g ()=p (opt::just 2)";
    check(
        src,
        &[
            ("p", "opt '_a -> opt ('_a | int)"),
            ("f", "() -> opt int"),
            ("g", "() -> opt int"),
        ],
    );
}
