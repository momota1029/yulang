use super::*;

thread_local! {
    pub(super) static INLINE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[test]
fn tuples_relocate_nested_reads_and_repeated_arguments() {
    for (body, expected) in [
        ("x.0+x.1", "(4, 7, 10, 7, 4)"),
        (
            "(x.0+x.1,x.0-x.1)",
            "((4, 0), (7, -3), (10, 0), (7, 3), (4, 0))",
        ),
        (
            "\n    my v = x.1-x.0\n    ((v,x.0),v)",
            "(((0, 2), 0), ((3, 2), 3), ((0, 5), 0), ((-3, 5), -3), ((0, 2), 0))",
        ),
    ] {
        INLINE.set(0);
        let s = compile(&format!(
            "my f x = {body}
my a = 1+1
my b = 3+2
(f (a,a), f (a,b), f (b,b), f (b,a), f (a,a))"
        ));
        assert_eq!(s.run(&mut vec![], 1).unwrap(), [expected]);
        assert_eq!(INLINE.get(), 3, "{body}");
    }
}

#[test]
fn product_replay_rejects_an_outer_read_and_mixed_tags() {
    INLINE.set(0);
    let s = compile(
        "my a = 1+1
my b = 2+3
my f x = (x+1, a)
(f b, f a, f b, f b)",
    );
    assert_eq!(
        s.run(&mut vec![], 1).unwrap(),
        ["((6, 2), (3, 2), (6, 2), (6, 2))"]
    );
    assert_eq!(INLINE.get(), 0);
    let s = compile(
        "my f x = (x.0+x.1,x.0*x.1)
my a = 1+1
my b = 3+2
my c = 4.0+2.0
(f (a,b),f (b,a),f (c,c),f (a,a))",
    );
    assert_eq!(
        s.run(&mut vec![], 1).unwrap(),
        ["((7, 10), (7, 10), (12.0, 36.0), (4, 4))"]
    );
    assert_eq!(INLINE.get(), 1);
}

#[test]
fn relocated_product_checks_the_current_branch_and_its_abort() {
    INLINE.set(0);
    let s = compile(
        "my f (x:int) =
    if x < 0: builtin::abort \"negative\"
    (x+x,x*x)
my a = 1+1
my b = 3+2
(f a, f b, f (a-b))",
    );
    assert_eq!(INLINE.get(), 1);
    assert!(matches!(s.run(&mut vec![], 1), Err(RunError::Abort(s)) if s.as_ref()=="negative"));
}

fn compile(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap()
}

const CURVE: &str = "my curve (x: float) =
    my a = x*x-1.0
    my b = a*a-2.0
    my c = b*b-3.0
    if c > x: c else: x-c
";

#[test]
fn repeated_calls_share_code_but_keep_separate_results() {
    let int_curve = CURVE.replace("float", "int").replace(".0", "");
    let one = compile(&format!("{int_curve}curve (0+1)"));
    let mut script = compile(&format!(
        "{int_curve}my a = curve (0+1)
my b = curve (2+1)
my c = curve (2+2)
a
b
c"
    ));
    assert!(script.code.initializer_count() < 2 * one.code.initializer_count());
    assert!(
        script
            .steps
            .read()
            .iter()
            .any(|s| matches!(s, Step::EvalRange { start, end } if end - start > 1))
    );
    assert!(script.words.is_some());
    for _ in 0..2 {
        assert_eq!(script.run(&mut vec![], 1).unwrap(), ["0", "3841", "49726"]);
        // Also exercise the general VM on the same checked control.
        script.words = None;
    }
}

#[test]
fn first_call_can_be_skipped() {
    let s = compile(&format!(
        "{CURVE}my n = 3.0+0.0
my a = if n < 0.0: curve n else: 7.0
my b = curve n
my c = curve (0.0+1.0)
(a,b,c)"
    ));
    assert!(
        s.steps
            .read()
            .iter()
            .any(|s| matches!(s, Step::EvalRange { .. }))
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(7.0, 3841.0, 0.0)"]);
}

#[test]
fn the_first_argument_can_also_be_a_free_variable() {
    let s = compile(
        "my seed = 2.0+1.0
my curve (x: float) =
    my a = x*x
    my b = a*a
    my c = b+x
    c+seed
(curve seed, curve (1.0+1.0), curve seed)",
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(87.0, 21.0, 87.0)"]);
}

#[test]
fn preserve_numeric_instances() {
    let s = compile(
        "my curve x =
    my a = x*x
    my b = a*a
    my c = b+x
    c+x
(curve (1+2), curve (1.0+1.0), curve (3+1), curve (0.5+0.5))",
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(87, 20.0, 264, 3.0)"]);
}

#[test]
fn output_is_still_published_once_per_call() {
    let s = compile(
        "my curve (x: float) =
    my a = x*x
    my b = a*a
    my c = b+x
    say x
    c+x
(curve (1.0+1.0), curve (2.0+1.0))",
    );
    let mut out = Vec::new();
    assert_eq!(s.run(&mut out, 1).unwrap(), ["(20.0, 87.0)"]);
    assert_eq!(out, b"2.0\n3.0\n");
}

#[test]
fn a_private_partition_can_abort_on_a_later_input() {
    let src = r#"my field(s: str) = {
    my (lf,_,_) = builtin::str_partition s "\n"
    my (cr,_,_) = builtin::str_partition s "\r"
    if lf or cr: builtin::abort "newline"
    s
}
my a = field ("a"+"1")
my b = field ("b"+"2")
(a,b)"#;
    let s = compile(src);
    assert!(
        s.steps
            .read()
            .iter()
            .any(|s| matches!(s, Step::EvalRange { .. }))
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), [r#"("a1", "b2")"#]);
    let s = compile(&src.replace("b\"+", "b\\n\"+"));
    assert!(matches!(s.run(&mut vec![], 1), Err(RunError::Abort(s)) if s.as_ref() == "newline"));
}

fn input_transfers(s: &Script) -> usize {
    s.steps
        .read()
        .iter()
        .filter(|step| matches!(step, Step::Set { .. }))
        .count()
}

#[test]
fn a_partial_and_swapped_arguments_share_without_aliasing() {
    let s = compile(
        "my score (x: int) (y: int) =
    my a = x*x-y
    my b = 2*x+3*y
    my c = a*b-y
    if x > y: c-x else: c+y
my x = 3+1
my y = 3+2
my f = score x
(f x, score y x, f y, score x x)",
    );
    assert_eq!(input_transfers(&s), 6);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(240, 453, 253, 240)"]);
}

#[test]
fn field_order_is_independent_of_the_input_layout() {
    let s = compile(
        "my score r =
    my x = r.x
    my y = r.y
    my a = x*x-y
    my b = 2*x+3*y
    my c = a*b-y
    c-x+y
my x = 3+1
my y = 3+2
(score {x:x,y:x},score {y:x,x:y},score {y:y,x:x},score {x:x,y:x})",
    );
    assert_eq!(input_transfers(&s), 6);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(236, 457, 249, 236)"]);
}

#[test]
fn repeated_float_fields_keep_the_same_numeric_selection() {
    let mut src = String::from(
        "struct point {x:float,y:float}
my score (r: point) =
    my x = r.x
    my y = r.y
    my a = x*x+y
    my b = a*a+x
    my c = b*b-y
    my d = c+y-x
    d*x+d*y
",
    );
    for _ in 0..24 {
        src.push_str("score (point {x:0.5+0.5,y:1.5+0.5})\n");
    }
    let s = compile(&src);
    assert_eq!(input_transfers(&s), 2 * 23);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), vec!["297.0"; 24]);
}

#[test]
fn different_record_fields_and_types_fall_back() {
    let s = compile(
        "my score r =
    my a = r.x*r.x
    my b = a*a
    my c = b+r.x
    c+r.x
(score {x:1+1}, score {x:1.0+1.0}, score {x:2+1,y:1+1}, score {x:0+1})",
    );
    assert_eq!(input_transfers(&s), 1);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(20, 20.0, 87, 3)"]);
}

#[test]
fn leave_short_integer_scaling_calls_inline_when_transfers_would_cost_more() {
    let s = compile(
        "my scaled(size: int, n: int) = std::int::div(size*n+500, 1000)
my a = 10+1
my b = 700+50
(scaled a b, scaled b b, scaled a a)",
    );
    assert_eq!(input_transfers(&s), 0);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(8, 563, 0)"]);
}

#[test]
fn short_branches_relocate_past_a_skipped_call_and_aliased_inputs() {
    let s = compile(
        "my larger(x: int, y: int) = if x > y: x else: y
my a = 3+1
my b = 3+2
my f = larger a
my skipped = if a > b: f b else: 0
(skipped, larger b a, f a, f b, larger a a)",
    );
    assert_eq!(input_transfers(&s), 0);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(0, 5, 4, 5, 4)"]);
}

#[test]
fn short_checks_return_the_current_input_and_can_abort() {
    let src = r#"my checked(x: int, limit: int) =
    if x > limit: builtin::abort "over limit"
    x
my a = 3+1
my b = 3+2
(checked a b, checked b b, checked a a)"#;
    let s = compile(src);
    assert_eq!(input_transfers(&s), 0);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(4, 5, 4)"]);
    let s = compile(&src.replace("checked b b", "checked b a"));
    assert!(matches!(s.run(&mut vec![], 1), Err(RunError::Abort(s)) if s.as_ref() == "over limit"));
}

#[test]
fn single_step_local_helpers_use_the_current_inputs_and_numeric_instance() {
    let s = compile(
        "my pair a b =
    my sq x = x*x
    (sq a, sq b)
(pair (2+1) (3+1), pair (0.5+1.0) (1.5+1.0), pair (4+1) (5+1))",
    );
    assert_eq!(input_transfers(&s), 0);
    assert_eq!(
        s.run(&mut vec![], 1).unwrap(),
        ["((9, 16), (2.25, 6.25), (25, 36))"]
    );
}

#[test]
fn a_local_helper_keeps_the_capture_of_each_enclosing_call() {
    let s = compile(
        "my pair offset x =
    my shift y = y+offset
    (shift x, shift (x+1))
(pair 1 (2+1), pair 10 (2+1))",
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["((4, 5), (13, 14))"]);
}

#[test]
fn fixed_arguments_match_by_name_and_value_without_occupying_registers() {
    let s = compile(
        "my curve x k =
    my a = x*x
    my b = a*a
    my c = b+x
    my d = c+x
    d+k
my a = 1+1
my b = 2+1
(curve a 10, curve a 10, curve b 10, curve a 20, curve b a, curve a b, curve b 10)",
    );
    // Two replays with one variable, one with two variables.
    assert_eq!(input_transfers(&s), 4);
    assert_eq!(
        s.run(&mut vec![], 1).unwrap(),
        ["(30, 30, 97, 40, 89, 23, 97)"]
    );
}

#[test]
fn fixed_float_arguments_preserve_negative_zero() {
    let s = compile(
        "my mul x k = x*k
my a = 1.0+1.0
(mul a 0.0, mul a 0.0, mul a (-0.0), mul a 0.0)",
    );
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(0.0, 0.0, -0.0, 0.0)"]);
}

#[test]
fn distinct_literals_do_not_reserve_shared_registers() {
    let src = "my curve x k =
    my a = x*x
    my b = a*a
    my c = b+x
    my d = c+x
    d+k
my a = 1+1
(curve a 10, curve a 20, curve a 30)";
    let s = compile(src);
    let direct = compile(
        "my a = 1+1
({my x = a*a; x*x+a+a+10}, {my x = a*a; x*x+a+a+20}, {my x = a*a; x*x+a+a+30})",
    );
    assert_eq!(s.code.initializer_count(), direct.code.initializer_count());
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(30, 40, 50)"]);
}

#[test]
fn a_replayed_parent_preserves_flow_from_the_current_input_of_a_nested_fold() {
    let src = r"my f (x: int) = (0..<1).fold false (\a i -> x)
my h (x: int) = f (x+0)
my g (x: int) = f x
my a = 1+1
my b = 3+4
(h a, g b, g a, b+1)";
    INLINE.set(0);
    let s = compile(src);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(2, 7, 2, 8)"]);
    // First f inside g, then g itself. Both calls to f are at the same depth.
    assert_eq!(INLINE.get(), 2);
}

#[test]
fn a_replayed_fold_keeps_the_step_result_flow_into_each_accumulator() {
    let src = r"my f (x: int) = (0..<x).fold 0 (\a i -> true)
my n = 1+1
my z = 1-1
(f n, f z, f n)";
    INLINE.set(0);
    let s = compile(src);
    assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(true, 0, true)"]);
    assert_eq!(INLINE.get(), 2);
    let lib = Prelude::standard().unwrap();
    for public in [false, true] {
        lib.check_at(src.into(), None, public).unwrap();
    }
}

#[test]
fn a_replayed_fold_keeps_its_accumulator_and_back_edge_local() {
    let mut s = compile(
        "my sum (x: int) =
    my add a i = a+x+i
    (0..<4).fold 0 add
my a = 2+1
my b = 5+2
my skipped = if a > b: sum a else: 0
(skipped, sum b, sum a, sum b, a, b)",
    );
    for _ in 0..2 {
        assert_eq!(s.run(&mut vec![], 1).unwrap(), ["(0, 34, 18, 34, 3, 7)"]);
        s.words = None;
    }
}

#[test]
fn a_literal_constructor_matches_the_whole_argument_list() {
    let s = compile(
        r#"struct badge {family:str,name:str,level:int}
my make family name = badge {family:family,name:name,level:1}
my a = make "A" "B"
my b = make "A" "B"
my c = make "B" "A"
my d = make "A" "B"
my e = make "A" ("C"+"D")
(a.name, b.level, c.family, c.name, d.family, e.name)"#,
    );
    assert_eq!(
        s.run(&mut vec![], 1).unwrap(),
        [r#"("B", 1, "B", "A", "A", "CD")"#]
    );
}

#[test]
fn a_record_with_literal_fields_does_not_hide_a_call_effect() {
    let s = compile(
        r#"struct badge {name:str}
my make name =
    say name
    badge {name:name}
((make "ok").name, (make "ok").name, (make "ok").name)"#,
    );
    let mut out = vec![];
    assert_eq!(s.run(&mut out, 1).unwrap(), [r#"("ok", "ok", "ok")"#]);
    assert_eq!(out, b"ok\nok\nok\n");
}
