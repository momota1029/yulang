//! §§3.3, 3b.3, 4.3. Only reads of values can join a producer
//! to its consumer before generalization.
use super::*;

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
                ("other", "() -> str"),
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
