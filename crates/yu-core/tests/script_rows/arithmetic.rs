//! §3.1, §5.2. The declared return type of the raw continuation
//! supplies the operands even before the enclosing function is called.
use super::*;

#[test]
fn arithmetic_roles_survive_both_unary_and_curried_calls() {
    let ty = "'a -> 'a where 'a: Add";
    for expr in ["x + x", "x.add x"] {
        let src = format!("our twice x = {expr}");
        check(&src, &[("twice", ty)]);
        let src = format!("{src}\nour relay x = twice x\nrelay 3\nrelay \"ha\"");
        check(&src, &[("twice", ty), ("relay", ty)]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["6", "\"haha\""]
        );
    }
    let src = "our plus x y = x+y
our partial x = x.add
our sub x y = x.sub y
our square x = x * x
our ratio x y = x.div y
our ratios () = (ratio 1 2, ratio 1 2.0)
(plus [1] [2], partial 2 3, sub 9 2, square 4, ratios ())";
    let add = "'a -> 'a -> 'a where 'a: Add";
    check(
        src,
        &[
            ("plus", add),
            ("partial", add),
            ("sub", "'a -> 'a -> 'a where 'a: Sub"),
            ("square", "'a -> 'a where 'a: Mul"),
            ("ratio", "'a -> 'a -> 'b where 'a: Div(out = 'b)"),
            ("ratios", "() -> (rat, float)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["([1, 2], 5, 7, 16, (1/2, 0.5))"]
    );
}

#[test]
fn ordered_calls_open_nested_demands_and_preserve_forward_declarations() {
    let src = "my first = twice 3
our repeat x = twice (twice x)
our twice x = x + x
first
repeat \"a\"
repeat 2";
    let ty = "'a -> 'a where 'a: Add";
    check(src, &[("repeat", ty), ("twice", ty)]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["6", "\"aaaa\"", "8"]
    );
}

#[test]
fn nested_calls_keep_distinct_roles_and_fresh_associated_results() {
    let src = "our twice x=x+x
our square x=x*x
our mix x=twice (square x)
our ratio x=x/x
our again x=ratio (ratio x)
mix 2
again 2
again 3.0";
    check(
        src,
        &[
            ("twice", "'a -> 'a where 'a: Add"),
            ("square", "'a -> 'a where 'a: Mul"),
            ("mix", "'a -> 'a where 'a: Mul, 'a: Add"),
            ("ratio", "'a -> 'b where 'a: Div(out = 'b)"),
            (
                "again",
                "'a -> 'b where 'a: Div(out = 'c), 'c: Div(out = 'b)",
            ),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["8", "1/1", "1.0"]
    );
    let direct = "my half x=x/2\nmy t=half 3\nhalf (half 2)\nhalf t";
    assert_eq!(
        compile(direct).run(&mut Vec::new(), 128).unwrap(),
        ["1/2", "3/4"]
    );
}

#[test]
fn anchored_arithmetic_does_not_default_to_int_in_a_unary_caller() {
    let ty = "'a -> 'b where ('a | int): Div(out = 'b)";
    for body in ["x / 2", "x.div 2"] {
        let src = format!("our half x = {body}\nour relay x = half x\nrelay 3.0");
        check(&src, &[("half", ty), ("relay", ty)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["1.5"]);
    }
}

#[test]
fn sharing_depends_on_variables_and_preserves_the_separate_operands() {
    check(
        "our both x y = (x+y,x)
our separate x y = (x+x, y+y)
our triple x y z = (x+y, y+z)
our joined x y z = (x/y, y/z)
our chain x y z = x+y+z",
        &[
            ("both", "'a -> 'b -> (('a | 'b), 'a) where ('a | 'b): Add"),
            ("separate", "'a -> 'b -> ('a, 'b) where 'a: Add, 'b: Add"),
            (
                "triple",
                "'a -> 'b -> 'c -> (('a | 'b | 'c), ('a | 'b | 'c)) where ('a | 'b | 'c): Add",
            ),
            (
                "joined",
                "'a -> 'b -> 'c -> ('d, 'd) where ('a | 'b | 'c): Div(out = 'd)",
            ),
            ("chain", "'a -> 'a -> 'a -> 'a where 'a: Add"),
        ],
    );
    for expr in ["x/y + x/y", "x.div y + x.div y"] {
        let src = format!("our h x y = {expr}\nh 2 3");
        check(
            &src,
            &[("h", "'a -> 'a -> 'b where 'a: Div(out = 'b), 'b: Add")],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["4/3"]);
    }
}

#[test]
fn open_shots_require_add_and_forward_the_unhandled_suffix() {
    let src = "act ask:
    our get: () -> int
our h(x:[ask] _) = catch x:
    ask::get(), k -> k 10 + k 20
    v -> v
our run () = h (ask::get() + ask::get())
our words () = h \"ha\"
my outer(x:[ask] _) = catch x: ask::get(), k -> outer (k 3)
outer (run ())
words ()";
    check(
        src,
        &[
            ("h", "'a ['r[ask]] -> ['r] 'a where 'a: Add"),
            ("run", "() -> [ask] int"),
            ("words", "() -> str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["36", "\"ha\""]
    );
}

#[test]
fn reinstallation_supplies_the_numeric_bound_for_the_value_arm() {
    let src = "act ask:
    our get: () -> int
our state(x:[ask] _,n:int) = catch x:
    ask::get(),k -> state(k n,n+1)
    v -> v+n
our run () = state(ask::get()+ask::get(),2)
run ()";
    check(
        src,
        &[
            (
                "state",
                "'a [ask, 'r] -> int -> ['r] ('a | int) where ('a | int): Add",
            ),
            ("run", "() -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9"]);
}

#[test]
fn open_arithmetic_keeps_the_lower_bound_and_shares_only_the_carrier() {
    let ty = "'a -> ('a | int) where ('a | int): Add";
    let src = "our inc x = x + 1
our chain x = inc (x.add 1) + 1
our whole () = inc 1
our fraction () = inc (1/2)
our real () = inc 1.5
(whole (), fraction (), real (), chain 1.5)";
    check(
        src,
        &[
            ("inc", ty),
            ("chain", ty),
            ("whole", "() -> int"),
            ("fraction", "() -> rat"),
            ("real", "() -> float"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(2, 3/2, 2.5, 4.5)"]
    );
    check(
        "our f x = (x + 1, x)\nour g () = f true",
        &[
            ("f", "'a -> (('a | int), 'a) where ('a | int): Add"),
            (
                "g",
                "() -> (('a | int | bool), bool) where ('a | int | bool): Add",
            ),
        ],
    );
}

#[test]
fn unsolved_arithmetic_is_generalized_until_a_concrete_use() {
    let lib = Prelude::standard().unwrap();
    for (src, arg, ty) in [
        (
            "our bad (x: bool) = x + x",
            "true",
            "bool -> ('a | bool) where ('a | bool): Add",
        ),
        (
            "our bad () = true + true",
            "()",
            "() -> ('a | bool) where ('a | bool): Add",
        ),
        (
            "our bad () = 1 + true",
            "()",
            "() -> ('a | int | bool) where ('a | int | bool): Add",
        ),
        (
            "our twice x = x+x\nour bad () = twice true",
            "()",
            "() -> ('a | bool) where ('a | bool): Add",
        ),
        (
            "our plus x y = x+y\nour bad () = plus 1 \"a\"",
            "()",
            "() -> ('a | int | str) where ('a | int | str): Add",
        ),
        (
            "our ratio x y = x.div y\nour bad () = ratio \"a\" \"b\"",
            "()",
            "() -> 'a where str: Div(out = 'a)",
        ),
        (
            "our bad () = [1].sub [2]",
            "()",
            "() -> ('a | array int) where ('a | array int): Sub",
        ),
        (
            "our ratio x y = x/y\nour bad () = ratio [1] [2]",
            "()",
            "() -> 'a where array int: Div(out = 'a)",
        ),
        (
            "our f x = [x].sub [x]\nour bad x = f x",
            "1",
            "'a -> ('b | array 'a) where ('b | array 'a): Sub",
        ),
    ] {
        let script = compile(src);
        assert_eq!(script.schemes().last().unwrap().1.to_string(), ty, "{src}");
        let called = format!("{src}\nbad {arg}");
        let err = lib.compile_script(called.into()).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn reopening_a_derived_carrier_keeps_product_lowers_separate() {
    check(
        "our twice x = x+x
our pair y = twice (y,y)
our again z = pair z
our square x = (x*x,x)
our field y = square {n:y,}",
        &[
            ("twice", "'a -> 'a where 'a: Add"),
            ("pair", "'a -> ('b | ('a, 'a)) where ('b | ('a, 'a)): Add"),
            ("again", "'a -> ('b | ('a, 'a)) where ('b | ('a, 'a)): Add"),
            ("square", "'a -> ('a, 'a) where 'a: Mul"),
            (
                "field",
                "'a -> (('b | {n: 'a}), {n: 'a}) where ('b | {n: 'a}): Mul",
            ),
        ],
    );
}

#[test]
fn fixed_incompatible_outputs_are_rejected_before_a_call() {
    for src in [
        "our ratio x y = x/y\nour bad():int = ratio 1 2",
        "our bad ():int = 1 + true",
        "our inc x = x + 1\nour bad ():int = inc 1.5",
        "our bad ():int = [1].sub [2]",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn two_resumptions_read_the_same_nested_field() {
    let src = r#"act q:
    our take: {child?: {x?:int}} -> int
our test r = catch q::take r:
    q::take {child:{x}}, k -> k x + k x
    q::take _, k -> 50
catch (test {}): q::take _, k -> 0
catch (test {child:{x:3,},}): q::take _, k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("test", "{child?: {x?: int}} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["50", "6"]);
}

#[test]
fn two_numeric_resumes_retain_the_action_row() {
    let src = r#"act q:
    our take: {x:int} -> int
our f r = catch q::take r:
    q::take {x}, k -> k x + k 1
catch (f {x:8,}): q::take _,k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9"]);
}

#[test]
fn addition_of_text_resumes_concatenates() {
    let src = r#"act q:
    our take: {x:str} -> str
our f r = catch q::take r:
    q::take {x}, k -> k x + k "!"
catch (f {x:"hello",}): q::take _,k -> "bad""#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: str} -> [q] str")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["\"hello!\""]
    );
}

#[test]
fn integer_resumes_divide_to_a_rational() {
    let src = r#"act q:
    our take: {x:int} -> int
our f r = catch q::take r:
    q::take {x}, k -> k x / k 2
catch (f {x:1,}): q::take _,k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [q] rat")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1/2"]);
}

#[test]
fn an_intermediate_float_widens_the_next_result() {
    let src = r#"act q:
    our take: {x:int} -> int
our f r = catch q::take r:
    q::take {x}, k -> k x * 2.5 - k 1
catch (f {x:4,}): q::take _,k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [q] float")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9.0"]);
}

#[test]
fn the_other_operand_can_emit_a_different_operation() {
    let src = r#"act q:
    our take: {x:int} -> int
act a:
    our get: () -> int
our f r = catch q::take r:
    q::take {x}, k -> k x + a::get()
catch (f {x:9,}):
    q::take _,k -> 0
    a::get(),k -> k 3"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [a, q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["12"]);
}

#[test]
fn higher_order_calls_do_not_recheck_a_monomorphic_copy_of_an_open_body() {
    let src = "our ratio x=x/x
our again x=ratio (ratio x)
my double x=x+x
my square x=x*x
our mix x=double (square x)
my apply f x=f x
apply again 2
apply again 3.0";
    check(
        src,
        &[
            ("ratio", "'a -> 'b where 'a: Div(out = 'b)"),
            (
                "again",
                "'a -> 'b where 'a: Div(out = 'c), 'c: Div(out = 'b)",
            ),
            ("mix", "'a -> 'a where 'a: Mul, 'a: Add"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1/1", "1.0"]
    );
}

#[test]
fn recursive_arithmetic_keeps_each_selected_dictionary_on_back_edges() {
    let src = "our inc x = x+1
our f n = if n<1: inc n else: f (n-1)
our sum n = if n<1: n else: n + sum (n-1)
f 2.5
f 3
f (3/2)
sum 2
sum (3/2)
sum 2.5";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 1024).unwrap(),
        ["1.5", "1", "3/2", "3", "2/1", "4.5"]
    );
}

#[test]
fn a_closed_number_captured_by_an_index_and_a_float_product_stays_independent() {
    let src = r#"our f (d:int) =
    my half = 1*d
    my probs = (0..<3).fold []: \a i -> a+[3.0]
    my weight i = probs[2*half-i]+(i-half)*1.0
    weight 1
f 1"#;
    for source in [src.to_owned(), src.replace("1*d", "1")] {
        check(&source, &[("f", "int -> float")]);
        assert_eq!(compile(&source).run(&mut Vec::new(), 64).unwrap(), ["3.0"]);
    }
    let bad = src.replace("2*half", "2.0*half");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

#[test]
fn a_captured_numeric_quotient_retains_its_result_type() {
    let src = "our f (d:int) =
    my n=d/2
    my g()=(n+1,n+1.0,n)
    g()
f 1";
    check(src, &[("f", "int -> (rat, float, rat)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["(3/2, 1.5, 1/2)"]
    );
}

#[test]
fn lifted_additions_use_the_shared_carrier_without_widening_the_capture() {
    for source in [
        "our f d =\n    my n=d\n    my g()=(n+1,n+1.0,n)\n    g()",
        r"our f n =
    my g=\x -> x+1
    (g n,n+1.0,n)",
        "our f n =\n    my g()=n+1\n    my k()=g()\n    (k(),n+1.0,n)",
    ] {
        check(
            source,
            &[(
                "f",
                "'a -> (('a | float), ('a | float), 'a) where ('a | float): Add",
            )],
        );
        let src = format!("{source}\nf 1\nf (3/2)");
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["(2.0, 2.0, 1)", "(2.5, 2.5, 3/2)"],
            "{source}"
        );
    }
}

#[test]
fn shared_numeric_carriers_widen_only_the_operands_before_each_operation() {
    let src = "our inc x = x+1
our relay x = inc x
our mixed x y = (inc y, relay x, x.add 1, x+1.0, x)
our ratio x y = x/y
our divide x = (ratio x 0, x/3.0, x)
our out () = mixed 3 4
out ()
divide 3";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 1024).unwrap(),
        ["(5, 4.0, 4.0, 4.0, 3)", "(inf, 1.0, 3)"]
    );
    let src = "our mixed x y = (x+y, x+1, y+1, x, y)
mixed 1 2.0
mixed (1/2) 3";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 1024).unwrap(),
        ["(3.0, 2.0, 3.0, 1, 2.0)", "(7/2, 3/2, 4/1, 1/2, 3)"]
    );
    let src = "our mixed x = (x+1, x+1.0, x)
my (a,b,c) = mixed 3
my y:int = a
y";
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .is_err()
    );
}

#[test]
fn a_stored_prefix_preserves_the_open_operand_and_the_division_output() {
    let src = "our times x y = x*y
our ratio x y = x/y
our p = times 3
our q = ratio 3
our h () = (p 2, p 1.5, q 2, q 1.5)
h ()";
    check(
        src,
        &[
            ("times", "'a -> 'a -> 'a where 'a: Mul"),
            ("ratio", "'a -> 'a -> 'b where 'a: Div(out = 'b)"),
            ("p", "'a -> ('a | int) where ('a | int): Mul"),
            ("q", "'a -> 'b where ('a | int): Div(out = 'b)"),
            ("h", "() -> (int, float, rat, float)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(6, 4.5, 3/2, 2.0)"]
    );
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(format!("{src}\np true").into())
            .is_err()
    );
}

#[test]
fn string_order_is_lexicographic_on_scalars_without_normalization() {
    let src = "our before x = x < \"b\"
our after (x: str) (y: str) = x > y
(before \"a\", \"e\u{301}\" < \"é\", after \"😀\" \"\u{E000}\", \"ab\" > \"a\", \"a\" < \"a\", \"\" > \"b\")";
    check(
        src,
        &[("before", "str -> bool"), ("after", "str -> str -> bool")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(true, true, true, true, false, false)"]
    );
}

#[test]
fn string_order_requires_two_strings_even_in_unused_functions() {
    for src in [
        "\"a\" < 12",
        "our f () = false > \"x\"",
        "our f (x: int) = x < \"b\"",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn recursive_comparison_can_receive_its_string_operands_after_lowering() {
    let src = r#"our increasing x y n = if n == 0: x < y else: increasing y x (n - 1)
increasing "b" "a" 3"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["true"]);
}

#[test]
fn impossible_ordering_is_rejected_even_in_an_uncalled_body() {
    for (expression, operand) in [
        ("true < false", "false"),
        ("1 > true", "true"),
        ("{my x = true; 1 < x}", "x"),
    ] {
        for entry in ["7", "bad()"] {
            // An unrelated nominal implementation may defer operator selection.
            let prefix = "struct point {x:int} with:\n    pub p.lt b = b\n";
            let source = format!("{prefix}pub bad() = {expression}\n{entry}");
            let err = Prelude::standard()
                .unwrap()
                .compile_script(source.clone().into())
                .err()
                .unwrap_or_else(|| panic!("{source}"));
            assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
            assert_eq!(&source[err.range], operand, "{source}");
        }
    }
    let mixed = "pub bad() = 1 < \"text\"\n7";
    let error = Prelude::standard()
        .unwrap()
        .compile_script(mixed.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
    assert_eq!(&mixed[error.range], "1 < \"text\"");
    let good = r#"pub before(x) = x < 2
pub text(x) = x > "a"
struct point {x:int} with:
    pub p.lt b = b
pub custom() = (point {x:1}) < true
before(1)
text("b")
true == false
custom()"#;
    assert_eq!(
        compile(good).run(&mut Vec::new(), 128).unwrap(),
        ["true", "true", "false", "true"]
    );
}

#[test]
fn a_delayed_order_constrains_every_operand_even_in_a_discarded_call() {
    let lib = Prelude::standard().unwrap();
    for symbol in ["<", ">"] {
        for expr in [
            "cmp 1 \"text\"",
            "cmp true false",
            "cmp 1 (2,3)",
            "cmp [1] 2",
            "cmp () ()",
            "by cmp 1 \"bad\"",
            "{my f = cmp 1; f \"bad\"}",
            "{my r = {op:cmp,x:1}; r.op r.x \"bad\"}",
            "{my r = (cmp,1); r.0 r.1 \"bad\"}",
        ] {
            let src =
                format!("my cmp x y = x {symbol} y\nmy by f x y = f x y\nmy hidden() = {expr}\n42");
            let err = lib
                .compile_script(src.clone().into())
                .err()
                .unwrap_or_else(|| panic!("{src}"));
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
    let good = r#"my cmp x y = x < y
my by f x y = f x y
my f = cmp 1
(f 2.5, by cmp "a" "b", cmp 3 2)"#;
    assert_eq!(
        compile(good).run(&mut Vec::new(), 128).unwrap(),
        ["(true, true, false)"]
    );
}

#[test]
fn a_known_right_operand_does_not_choose_the_builtin_over_a_method() {
    let src = r#"struct point {x:int} with:
    pub p.lt b = b
my cmp x y = x < y
my before x = cmp x 3
before (point {x:1})"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["3"]);
}

#[test]
fn only_a_visible_method_on_the_actual_receiver_can_replace_primitive_order() {
    let lib = Prelude::standard().unwrap();
    for args in ["(other {x:1}) 3", "(just 1) 3", "1 (2,3)", "1 \"bad\""] {
        let src = format!(
            "struct point {{x:int}} with:
    pub p.lt y = y
struct other {{x:int}}
my cmp x y = x < y
my f x y = cmp x y
my hidden() = f {args}
42"
        );
        let err = lib
            .compile_script(src.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn equality_accepts_negative_operands_in_conditions_and_values() {
    let source = "my f v = if v == -1: 8 else: v
(f (-1), f 3, -2==-2, 0 == -1)";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        ["(8, 3, true, false)"]
    );
}

#[test]
fn inclusive_comparisons_preserve_the_ordering_domain_through_calls() {
    let lib = Prelude::standard().unwrap();
    for op in [">=", "<="] {
        check(
            &format!("our cmp (x:int) (y:int) = x {op} y\nour word x = x {op} \"a\""),
            &[("cmp", "int -> int -> bool"), ("word", "str -> bool")],
        );
        for body in [r#"cmp 1 "bad""#, "cmp true false", "{my f=cmp 2; f false}"] {
            let src = format!("my cmp x y = x {op} y\nmy bad() = {body}\n42");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn inclusive_comparisons_use_the_receivers_methods() {
    let src = "struct P {x:int} with:
    pub p.lt q = p.x < q.x
    pub p.gt q = p.x > q.x
    pub p.eq q = p.x == q.x
my a = P {x:4}
my b = P {x:5}
(a <= a, a >= a, a <= b, a >= b)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(true, true, true, false)"]
    );
}
