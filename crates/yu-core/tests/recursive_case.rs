#![cfg(feature = "syntax")]
//! §3.7, §3b.4 and §3c.5. Exercise both public source paths.
use std::fmt::Write;
use yu_core::{
    effect::nominal::syntax::{Cause, Prelude, script::RunError},
    fatal::Exit,
    recursive::branch::{Outcome, Value},
};

fn lib() -> &'static Prelude {
    Prelude::standard().unwrap()
}

fn roots(src: &str) -> Vec<String> {
    lib()
        .compile_script(src.into())
        .unwrap()
        .run(&mut Vec::new(), 1024)
        .unwrap()
}

fn integer(src: &str, n: i32) {
    let p = lib().compile_program(src.into()).unwrap();
    let result = Some(Exit::Return(Outcome::Value(Value::Num(n.into()))));
    assert_eq!(p.run(0, Value::Bit(false), 1024), result, "{src}");
    let exe = p.into_image().link().unwrap();
    assert_eq!(exe.run(0, Value::Bit(false), 1024), result, "{src}");
    assert_eq!(roots(src), [n.to_string()], "{src}");
}

#[test]
fn named_labeled_unit_arm_binds_unit_only_in_its_body() {
    let src = include_str!("fixtures/labeled-unit-binding.yu");
    let (script, types) = lib().inspect_script(src.into()).unwrap();
    assert_eq!(types[0], ("identity".into(), Some("() -> ()".into())));
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 100).unwrap(), ["()", "(42, 41)"]);
    assert_eq!(out, b"()\n()\n");
    for source in [
        "case 'c (): item -> {my value:int=item; value}",
        "case 'c (): item if false -> item",
        "case 'c (): true -> 7",
        "case 'c (): nil -> 7",
        "enum color = red | blue\nuse color::*\ncase 'c (): red -> 7",
    ] {
        assert!(lib().compile_script(source.into()).is_err(), "{source}");
    }
}

#[test]
fn labeled_unit_case_keeps_captures_on_restart() {
    let literal = include_str!("fixtures/labeled-unit-case.yu");
    for source in [literal.to_owned(), literal.replace("(): () ->", "(): _ ->")] {
        let (script, types) = lib().inspect_script(source.into()).unwrap();
        assert_eq!(types, [("result".into(), Some("() -> [out] int".into()))]);
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 100).unwrap(), ["42"]);
        assert_eq!(out, b"1\n2\n");
    }
    for source in [
        "case 'c (): () if false -> 9",
        "case 'c (): ((),) -> 9",
        "case 'c 7: () -> 9",
        "case 'c (): () -> 'c.again 7",
    ] {
        assert!(lib().compile_script(source.into()).is_err(), "{source}");
    }
}

#[test]
fn named_collection_is_callable_in_tail_and_non_tail_positions() {
    let src =
        "my result = case 'count 3:\n    0 -> \"done\"\n    n -> 'count.again (n - 1)\nsay result";
    let mut out = Vec::new();
    lib()
        .compile_script(src.into())
        .unwrap()
        .run(&mut out, 16)
        .unwrap();
    assert_eq!(out, b"done\n");
    for op in ["'count.again", "again 'count"] {
        integer(
            &format!("case 'count 10: 0 -> 0, n -> n + {op} (n - 1)"),
            55,
        );
    }
    integer("case 'c true: true -> 'c.again false, false -> 3", 3);
}

#[test]
fn recursion_uses_runtime_depth_and_does_not_expand_at_compile_time() {
    let c = lib()
        .compile_script("case 'c 100000: 0 -> 7, n -> 'c.again (n - 1)".into())
        .unwrap();
    assert!(matches!(c.run(&mut Vec::new(), 20), Err(RunError::Timeout)));
    assert_eq!(c.run(&mut Vec::new(), 100_010).unwrap(), ["7"]);
    let forever = lib()
        .compile_script("case 'c 1: n -> 'c.again n".into())
        .unwrap();
    assert!(matches!(
        forever.run(&mut Vec::new(), 200),
        Err(RunError::Timeout)
    ));
}

#[test]
fn inner_label_shadows_only_the_same_name() {
    integer(
        "case 'outer 100: 0 -> 3, n -> (case 'inner (n - 1): 0 -> 4, x -> 'outer.again x)",
        4,
    );
    integer(
        "case 'c 10: 0 -> 100, x -> (case 'c (x - 1): 0 -> 1, n -> 'c.again (n - 1))",
        1,
    );
    let src = "case 'c 40: 0 -> 8, x -> 'absent.again x";
    let e = lib().compile_program(src.into()).err().unwrap();
    assert_eq!(e.cause, Cause::UnhandledLabel("'absent".into()));
}

#[test]
fn interval_scan_does_not_sort_the_arms_or_evaluate_later_guards() {
    integer("case 2: 2..5 -> 8, 1..4 -> 7, _ -> 10", 8);
    integer("case -3: ..-4 -> 0, -3..-1 -> 7, 0.. -> 9", 7);
    integer("case 10: 0x0..0xa -> 5, _ -> 0", 5);
    integer(
        "case 0: ..-1000000000000000000000000000000000 -> 9, -999999999999999999999999999999999.. -> 42",
        42,
    );
    integer("case 1: x if x < 0 -> 8, 1 -> 2, _ -> 0", 2);
    integer("case false: true if (1 / 0) > 0 -> 100, _ -> 42", 42);
    integer("case 1: 1 -> 2, _ if (1 / 0) == 0 -> 0, _ -> 3", 2);
}

#[test]
fn coverage_does_not_count_guards_or_fill_gaps() {
    for src in [
        "case 2: ..-1 -> 0, 1.. -> 2",
        "case 0: ..-1 -> 0, 0 if true -> 1, 1.. -> 2",
        "case true: true -> 1, false if true -> 0",
        "case 42: x if true -> 0",
        "my unused x = case x: 0 -> 1\ntrue",
    ] {
        let p = lib().compile_program(src.into()).err().unwrap();
        assert_eq!(p.cause, Cause::NonExhaustiveCase, "{src}");
        let s = lib().compile_script(src.into()).err().unwrap();
        assert_eq!(s.cause, Cause::NonExhaustiveCase, "{src}");
    }
}

#[test]
fn check_the_domain_on_reentry_and_every_body_even_after_a_wildcard() {
    for src in [
        "case 0.5: ..0 -> 11, 1.. -> 13",
        "case 'c 0: ..0 -> 'c.again 0.5, 1.. -> 0",
        "case 'c 0: ..0 -> again 'c (1 / 2), 1.. -> 0",
        "case 'c 0: 0 -> 8, x -> 'c.again true",
        "case 42: _ -> 0, 42 -> true + 1",
        "case 0: _ -> 3, _ if 1 -> 42",
    ] {
        assert!(lib().compile_program(src.into()).is_err(), "{src}");
        assert!(lib().compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn even_a_wildcard_evaluates_the_scrutinee() {
    let src = "case (builtin::abort \"bad\"): _ -> 0";
    let p = lib().compile_program(src.into()).unwrap();
    assert_eq!(
        p.run(0, Value::Bit(false), 8),
        Some(Exit::Abort("bad".into()))
    );
    let s = lib().compile_script(src.into()).unwrap();
    assert!(matches!(s.run(&mut Vec::new(), 8), Err(RunError::Abort(msg)) if &*msg=="bad"));
}

#[test]
fn script_links_captures_and_ordinary_dependencies_once() {
    integer("my a = 2 + 1\ncase 'c a: 0 -> a, n -> 'c.again (n - 1)", 3);
    let src = "my f x = x + 1\nmy g x = f (x * 2)\ncase 10: i -> g i\ncase 1: j -> f j";
    assert_eq!(roots(src), ["21", "2"]);
    integer(
        "my inc n = n + 1\nmy f n = case 'k n: 0 -> 5, n -> inc ('k.again (n - 1))\nf 10",
        15,
    );
}

#[test]
fn named_calls_and_lifted_arms_share_one_recursive_component() {
    integer(
        "my e n = case n: 0 -> 1, i -> o (i - 1)\nmy o n = case n: 0 -> 0, i -> e (i - 1)\ne 8",
        1,
    );
}

#[test]
fn flat_block_does_not_use_one_host_stack_frame_per_row() {
    let mut src = String::from("case 2047:\n");
    for i in 0..2048 {
        writeln!(&mut src, "    {i} -> {i}").unwrap();
    }
    src.push_str("    _ -> 999");
    integer(&src, 2047);
}
