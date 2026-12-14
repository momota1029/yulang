//! §§3.3, 3b.3, 4.3. Only reads of values can join a producer
//! to its consumer before generalization.
use super::*;

#[test]
fn deferred_default_schemes_reach_callers_after_initialization() {
    let src = "our pick r = case r: {x=later} -> x
our take () = pick {}
my later = 22
take ()";
    check(
        src,
        &[("pick", "{x?: 'a} -> ('a | int)"), ("take", "() -> int")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["22"]);

    let src = "act q:
    our take: {x?:int} -> int
our pick r = catch q::take r: q::take {x=fallback}, k -> x
my fallback = 40 + 2
pick {}
pick {x:12,}";
    check(src, &[("pick", "{x?: int} -> int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["42", "12"]
    );
}

#[test]
fn a_late_value_does_not_split_consumers_of_a_pending_default() {
    for middle in ["", "my between = 88\n"] {
        let src = format!(
            "our pick r = case r: {{x=later}} -> x
my later = 22
our take () = pick {{}}
{middle}our call () = take ()"
        );
        check(
            &src,
            &[
                ("pick", "{x?: 'a} -> ('a | int)"),
                ("take", "() -> int"),
                ("call", "() -> int"),
            ],
        );
    }
}

#[test]
fn missing_defaults_report_the_use_even_without_a_caller() {
    let prelude = Prelude::standard().unwrap();
    for src in [
        "our f r = case r: {x=missing} -> x",
        "our f r = case r: {x=missing ()} -> x",
        "our f r = case r: {x=missing,missing=1} -> x",
        "our f r = case r: {x=later,y=missing} -> y\nmy later = 3",
        "act q:
    our take: {child?:{x:int}} -> int
our f r = catch q::take r: q::take {child=missing}, k -> 1",
    ] {
        let err = prelude
            .compile_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::Unknown("missing".into()), "{src}");
        assert_eq!(err.range.start, src.find("missing").unwrap(), "{src}");
        assert_eq!(&src[err.range], "missing", "{src}");
    }
}

#[test]
fn argument_keys_do_not_link_the_caller_to_a_global() {
    for call in ["row(run=1)", "row {run:1}", "row({run:1})"] {
        let src = format!(
            r#"my row {{run}} = run
our pick r = {{..r,child:{{z:{call},}}}}
our run r = (pick r).child.z
our other () = (pick {{child:"ok",}}).child
other()"#
        );
        check(
            &src,
            &[
                ("pick", "{child?: 'a, ..} -> {child: ('a | {z: int}), ..}"),
                ("run", "{child?: {z: 'a}, ..} -> ('a | int)"),
                ("other", "() -> str"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["\"ok\""]);
    }
}

#[test]
fn the_default_reads_an_earlier_binding_in_a_parameter_or_local_pattern() {
    for pick in [
        "our pick {run, child={z:run,}} = child",
        "our pick {run: alias, child={z:alias,}} = child",
        "our pick x = {my {run, child={z:run,}} = x; child}",
    ] {
        let consumer = if pick.contains("alias") {
            "alias"
        } else {
            "run"
        };
        let src = format!(
            r#"{pick}
our {consumer} r = (pick r).z
our other () = pick {{run:1,child:"ok"}}
other()"#
        );
        check(
            &src,
            &[
                ("pick", "{child?: 'a, run: 'b} -> ('a | {z: 'b})"),
                (consumer, "{child?: {z: 'a}, run: 'b} -> ('b | 'a)"),
                ("other", "() -> (str | {z: int})"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["\"ok\""]);
    }
}

#[test]
fn a_default_precedes_its_own_binding_and_can_close_a_cycle() {
    let src = "our pick {f = f 1} = f
our f x = if true: x else: pick {f:2,}
pick {}";
    check(
        src,
        &[
            ("pick", "{f?: 'a} -> ('a | int)"),
            ("f", "'a -> ('a | int)"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1"]);
}

#[test]
fn shorthand_fields_and_colon_applications_still_read_the_value() {
    let pun = "our make x = {run,}
our run x = if true: x else: (make 0).run x
(make 0).run 1";
    check(
        pun,
        &[("make", "any -> {run: 'a -> 'a}"), ("run", "'a -> 'a")],
    );
    let colon = "our forward z = {x:1}
our x v = if true: v else: forward 0
forward 2";
    check(
        colon,
        &[("forward", "any -> int"), ("x", "'a -> ('a | int)")],
    );
    for src in [pun, colon] {
        assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1"]);
    }
}
