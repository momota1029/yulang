//! §§4.5, 5.4–5.5. Crossing a typed tag boundary still has one caller.
use super::*;

const ASK: &str = r"pub act ask:
    our get: () -> int
my inside (a:[ask] _) = catch a: ask::get(), k -> k 1
my outside (a:[ask] _) = catch a: ask::get(), k -> k 42
my emit () = ask::get()";

#[test]
fn a_tagged_callback_observes_the_same_permissions_as_a_direct_parameter() {
    for (row, shown, expected) in [
        ("", "'e", "42"),
        ("[] ", "'e", "42"),
        ("[ask] ", "'e[ask]", "1"),
        ("[_] ", "'e[_]", "1"),
    ] {
        let src = format!(
            "{ASK}
pub test (x: :f (() -> {row}int)) = case x: :f f -> inside (f())
my wrapped data = test data
outside (test (:f emit))
outside (wrapped (:f emit))"
        );
        let signature = format!(":f (() -> [{shown}] int) -> ['e] int");
        check(&src, &[("test", &signature)]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 100).unwrap(),
            [expected, "42"],
            "{src}"
        );
    }
}

#[test]
fn the_selected_tag_supplies_the_contract_even_after_a_runtime_choice() {
    let src = format!(
        "{ASK}
pub test (x: :{{f (() -> [ask] int), a int}}) = case x:
    :f f -> inside (f())
    :a n -> n
my choose b = if b: :f emit else: :a 0
outside (test (choose true))
outside (test (choose false))"
    );
    check(
        &src,
        &[("test", "(:a int | :f (() -> ['e[ask]] int)) -> ['e] int")],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 100).unwrap(), ["1", "0"]);
}

#[test]
fn two_callback_tags_keep_distinct_masks() {
    let src = format!(
        "{ASK}
pub both (x: (:f (() -> [ask] int) | :g (() -> int))) = case x:
    :f f -> inside (f())
    :g g -> inside (g())
outside (both (:f emit))
outside (both (:g emit))"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 100).unwrap(),
        ["1", "42"]
    );
}

#[test]
fn indexing_preserves_the_grant_and_mapping_crosses_another_boundary() {
    let src = format!(
        "{ASK}
pub first (xs: list (:f (() -> [ask] int))) = case xs[0]: :f f -> inside (f())
pub mapped (xs: list (:f (() -> [ask] int))) =
    xs.map (\\t -> case t: :f f -> inside (f()))
outside (first [:f emit])
outside (mapped [:f emit])
outside (outside (mapped [:f emit, :f emit]))
outside (mapped [])"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 100).unwrap(),
        ["1", "[42]", "[42, 42]", "[]"]
    );
    // §5.3. Resuming the first request does not reinstall the handler.
    let single = src.replace(
        "outside (outside (mapped [:f emit, :f emit]))",
        "outside (mapped [:f emit, :f emit])",
    );
    let err = Prelude::standard()
        .unwrap()
        .compile_script(single.into())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)));
}

#[test]
fn checking_a_function_in_a_tag_does_not_invoke_it() {
    let src = r"pub stored (): :f (int -> [out] int) = :f (\x -> {say x; x + 1})
pub apply (x: :f ('a -> 'a)) (v:'a) = case x: :f f -> f v
my saved = stored()
say 0
apply saved 2";
    let mut out = Vec::new();
    let values = compile(src).run(&mut out, 100).unwrap();
    assert_eq!(out, b"0\n2\n");
    assert_eq!(values, ["()", "3"]);
}

#[test]
fn an_unused_tagged_callback_checks_both_endpoints_and_the_effects() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "pub take(x: :f (int -> int)) = x\nmy bad () = take (:f 2)",
        "pub take(x: :f (int -> int)) = x\nmy bad () = take (:f (\\n -> true))",
        "pub take(x: :f (int -> int)) = x\nmy bad () = take (:f (\\n -> if n: 1 else: 0))",
        "pub take(x: :f (int -> int)) = case x: :f f -> f true",
        "pub stored (): :f (int -> int) = :f (\\x -> true)",
        "pub stored (): :f (int -> [] int) = :f (\\x -> {say x; x})",
    ] {
        let err = lib.inspect_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        let err = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
    for src in [
        "pub take(x: :f (() -> [missing] int)) = 0",
        "pub take(x: :outer (:f (() -> [missing] int))) = 0",
        "pub stored (): :f (int -> [missing] int) = :f (\\x -> x)",
    ] {
        let err = lib.inspect_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::Unknown("missing".into()), "{src}");
        assert_eq!(&src[err.range], "missing");
    }
}
