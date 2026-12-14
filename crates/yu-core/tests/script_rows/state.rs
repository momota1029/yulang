//! Computation rows survive partial application until the stage that
//! runs the handler body. Check the scheme before any actual call.
use super::*;
use yu_core::effect::infer::Row;

const ASK: &str = "act ask:
    our get: () -> int
";

#[test]
fn bare_resume_in_a_private_handler_escapes_the_last_arrow() {
    for (module, export) in [("", "delay"), ("mod math:\n", "math::delay")] {
        let decl = "my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> k n
    v -> 99
pub delay (x: [ask] _) = h x";
        let decl = if module.is_empty() {
            decl.to_owned()
        } else {
            format!("{module}    {}", decl.replace('\n', "\n    "))
        };
        let source = format!(
            "{ASK}{decl}
our relay (x: [ask] _) = {export} x 20
our run () = relay (ask::get() + ask::get())"
        );
        check(
            &source,
            &[
                (export, "'a ['r[ask]] -> int -> ['r] ('a | int)"),
                ("relay", "'a ['r[ask]] -> ['r] ('a | int)"),
                ("run", "() -> [ask] int"),
            ],
        );
        let src = format!("{source}\ncatch run(): ask::get(), j -> j 22");
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    }
}

#[test]
fn later_state_parameter_preserves_protection_and_strict_effects() {
    let src = format!(
        "{ASK}our h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> h(k n, n+1)
    v -> (v,n)
our before(n: int, x: [ask] _) = h(x, n)
our after (x: [ask] _) = h x
our get () = ask::get()"
    );
    let ty = "'a [ask, 'r] -> int -> ['r] ('a, int)";
    check(
        &src,
        &[
            ("h", ty),
            ("before", "int -> 'a [ask, 'r] -> ['r] ('a, int)"),
            ("after", ty),
            ("get", "() -> [ask] int"),
        ],
    );
    let script = compile(&src);
    let schemes = script.schemes();
    let raw = schemes[3]
        .1
        .activate(&[], &[Row::new()])
        .unwrap()
        .steps
        .remove(0);
    let mut m = raw.iter().next().unwrap().clone();
    m.weight = vec![1, -1];
    let protected = Row::from([m]);
    let both = &raw | &protected;
    for i in [0, 2] {
        let f = &schemes[i].1;
        let partial = f.activate(&[], std::slice::from_ref(&both)).unwrap();
        assert_eq!(partial.steps, [Row::new()]);
        let call = f.activate(&[], &[both.clone(), raw.clone()]).unwrap();
        assert_eq!(call.steps, [Row::new(), both.clone()]);
        let pure = f.activate(&[], &[both.clone(), Row::new()]).unwrap();
        assert_eq!(pure.steps, [Row::new(), protected.clone()]);
    }
    let before = schemes[1].1.activate(&[], &[raw.clone(), both]).unwrap();
    assert_eq!(before.steps, [raw, protected]);
}

#[test]
fn only_a_visible_request_advances_the_inner_state() {
    let src = format!(
        "{ASK}my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> h(k n, n+1)
    v -> (v,n)
our hidden f y = h(f y, 4)
our visible (f: _ -> [ask] _) y = h(f y, 4)
my read () = ask::get()"
    );
    check(
        &src,
        &[
            ("hidden", "('a -> ['e] 'b) -> 'a -> ['e] ('b, int)"),
            ("visible", "('a -> ['e[ask]] 'b) -> 'a -> ['e] ('b, int)"),
        ],
    );
    let calls = format!(
        "{src}
catch hidden read (): ask::get(), k -> k 22
visible read ()"
    );
    assert_eq!(
        compile(&calls).run(&mut Vec::new(), 128).unwrap(),
        ["(22, 4)", "(4, 5)"]
    );
}

#[test]
fn a_delayed_handler_must_cover_the_entire_parent_to_name_a_residual() {
    let src = format!(
        "{ASK}    our post: () -> int
our stop(x: [ask] _, n: int) = catch x:
    ask::get(), _ -> n
    v -> 99
our read () = stop(ask::get(), 3)
our write () = stop(ask::post(), 3)"
    );
    check(
        &src,
        &[
            ("stop", "any ['r[ask]] -> int -> ['r] int"),
            ("read", "() -> int"),
            ("write", "() -> [ask] int"),
        ],
    );
}

#[test]
fn strict_argument_and_arm_requests_survive_the_computation_filter() {
    let src = format!(
        "{ASK}my stop(x: [ask] _, n: int) = catch x:
    ask::get(), _ -> n
    v -> 99
our send(x: [ask] _, n: int) = catch x:
    ask::get(), _ -> ask::get()
    v -> n
our first () = stop(ask::get(), ask::get())
our second () = send(ask::get(), 1)
our empty () = stop(ask::get(), 3)"
    );
    check(
        &src,
        &[
            ("send", "any [ask, 'r] -> int -> ['r, ask] int"),
            ("first", "() -> [ask] int"),
            ("second", "() -> [ask] int"),
            ("empty", "() -> int"),
        ],
    );
    let src = format!(
        "{src}
catch first(): ask::get(), k -> k 21
catch second(): ask::get(), k -> k 22
empty()"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["21", "22", "3"]
    );
}
