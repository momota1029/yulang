//! §5.5. Function arguments expose a parent. Its arms still dispatch by key.
use super::*;

const BOX: &str = "act box:
    our get: () -> int
    our peek: () -> int
my on_get(f: () -> [box] _) = catch f(): box::get(), k -> 1
my on_peek(f: () -> [box] _) = catch f(): box::peek(), k -> 2
my both(f: () -> [box] _) = catch f():
    box::get(), k -> 3
    box::peek(), k -> 4
my read() = box::get()
";

#[test]
fn callback_rows_require_every_declared_operation_of_the_parent() {
    let src = format!(
        "{BOX}my one() = 1
our hit() = on_get read
our miss() = on_peek read
our covered() = both read
our pure() = on_get one
our direct() = catch read(): box::get(), k -> 5"
    );
    check(
        &src,
        &[
            ("hit", "() -> [box] int"),
            ("miss", "() -> [box] int"),
            ("covered", "() -> int"),
            ("pure", "() -> int"),
            ("direct", "() -> int"),
        ],
    );
    let script = compile(&format!(
        "{src}\nboth hit\nboth miss\ncovered()\npure()\ndirect()"
    ));
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        ["1", "3", "3", "1", "5"]
    );
    let bad = format!("{src}\nour bad(): [] int = on_get read");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.clone().into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(&bad[err.range], "[]");
}

#[test]
fn callback_boundaries_survive_composition_and_do_not_force_unused_inputs() {
    let src = format!(
        r"{BOX}my nested(f: () -> [box] _) = on_peek (\() -> on_get f)
my choose h = on_get (\() -> h (read()))
my discard(x: [box] _) = 9
my handle(x: [box] _) = catch x: box::get(), k -> 6
our via() = nested read
our inline() = on_peek (\() -> on_get read)
our ignored() = choose discard
our direct() = choose handle
our used() = choose (\x -> x)"
    );
    check(
        &src,
        &[
            ("via", "() -> [box] int"),
            ("inline", "() -> [box] int"),
            ("ignored", "() -> int"),
            ("direct", "() -> int"),
            ("used", "() -> [box] int"),
        ],
    );
}

#[test]
fn a_live_lambda_or_recursive_call_has_the_same_callback_bound() {
    let src = format!(
        r"{BOX}my local(f: () -> [box] _, b) = if b: catch f(): box::get(), k -> 2
    else: local(read, true)
our recursive() = local((\() -> 0), false)
our inline() = (\(f: () -> [box] _) -> catch f(): box::get(), k -> 1) read
our guarded(f: () -> [box] _) = catch f():
    box::get(), k -> 3
    box::peek(), k if true -> 1
our partial() = guarded read"
    );
    check(
        &src,
        &[
            ("recursive", "() -> [box] int"),
            ("inline", "() -> [box] int"),
            ("guarded", "(() -> ['e[box]] 'a) -> ['e] ('a | int)"),
            ("partial", "() -> [box] int"),
        ],
    );
}

#[test]
fn a_retained_parent_does_not_send_a_caught_payload_to_an_outer_arm() {
    let src = r#"act state 'a:
    our get: () -> 'a
    our put: 'a -> ()
my run(f: () -> [state _] _) = catch f():
    state::put v, k -> 1
my emit() = {state::put "s"; 7}
my both(x: [state _] _) = catch x:
    state::get(), k -> 3
    state::put v, k -> v + 5
our hit() = run emit
our value() = both (hit())
value()"#;
    check(
        src,
        &[("hit", "() -> [state str] int"), ("value", "() -> int")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["1"]);
}
