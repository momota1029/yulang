#![cfg(feature = "syntax")]
//! ScriptTail.parallel, including back edges reached only after resuming.
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::Script};

fn compile(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

fn roots(src: &str) -> Vec<String> {
    compile(src).run(&mut Vec::new(), 16).unwrap()
}

#[test]
fn swap_arguments_before_rebinding() {
    let src = |n| format!("my swap n x y = if n==0: x else: swap (n-1) y x\nswap {n} 3 4");
    assert_eq!(roots(&src(10001)), ["4"]);
    assert_eq!(roots(&src(10000)), ["3"]);
    assert_eq!(
        compile(&src(1)).control_words(),
        compile(&src(10001)).control_words()
    );
}

#[test]
fn recursive_generator_is_lazy_and_keeps_its_current_argument() {
    let (handler, _) = include_str!("../../../examples/playground/msplit.yu")
        .split_once("my digit")
        .unwrap();
    let src = format!(
        "{handler}
my naturals n () = if search::pick(): n else: naturals (n+1) ()
my first=msplit(naturals 41 ())
my second=case first:
    :none -> :none
    :some (_,rest) -> msplit(rest())
case first:
    :none -> []
    :some (x,_) -> [x]
case second:
    :none -> []
    :some (x,_) -> [x]"
    );
    assert_eq!(roots(&src), ["[41]", "[42]"]);
}

#[test]
fn spelling_a_parameter_like_the_function_does_not_create_a_loop() {
    assert_eq!(
        roots(
            r"my apply apply = apply 41
apply (\x -> x+1)"
        ),
        ["42"]
    );
}

fn number(src: &str) -> String {
    let [value] = roots(src).try_into().unwrap();
    value
}

#[test]
fn a_local_recursion_reuses_the_functions_it_captured() {
    for (capture, expected) in [
        (r"my k = \x -> x + z", "9"),
        ("my k x = x + z", "9"),
        ("my k = add z", "9"),
        (r"my k = \x -> x + 1", "9"),
        ("my j = \\x -> x + z\n    my k = \\x -> j x * 2", "18"),
    ] {
        for (go, start) in [
            // A fresh window for each activation, then a tail jump.
            ("go i = if i == 0: 0 else: k i + go(i-1)", "go 3"),
            (
                "go(i, acc) = if i == 0: acc else: go(i-1, acc + k i)",
                "go(3, 0)",
            ),
        ] {
            let src = format!(
                "my add a b = a + b\nmy f z =\n    {capture}\n    my {go}\n    {start}\nf 1"
            );
            assert_eq!(number(&src), expected, "{src}");
        }
    }
    let queens = r"my queens n =
    my place(row, cols) =
        if row == n: 1
        else:
            my ok c =
                my chk(xs, d) = case xs:
                    [] -> true
                    [x, ..rest] -> if x == c or x == c + d or x == c - d: false else: chk(rest, d+1)
                chk(cols, 1)
            my go(c, acc) = if c == n: acc else: go(c+1, acc + (if ok c: place(row+1, [c] + cols) else: 0))
            go(0, 0)
    place(0, [])
queens 6";
    assert_eq!(number(queens), "4");
}

#[test]
fn a_captured_function_keeps_its_own_activation() {
    // The outer function is entered again before the inner loop goes on.
    let nested = r"my f(d, z) =
    my k = \x -> x * 10 + z
    my go i = if i == 0: 0 else:
        my a = if d == 0: 0 else: f(d-1, z+1)
        k i + a + go(i-1)
    go 2
f(1, 1)";
    assert_eq!(number(nested), "100");
    let escaped = r"my f z =
    my k = \x -> x + z
    my go i = if i == 0: 0 else: k i + go(i-1)
    go
my a = f 1
my b = f 10
(a 3, b 3, a 2)";
    assert_eq!(number(escaped), "(9, 36, 5)");
    // Both resumptions of each request read the same capture.
    let resumed = r"act tick:
    our next: () -> int
my f z =
    my k = \x -> x * z
    my go i = if i == 0: 0 else: k (tick::next()) + go(i-1)
    go 2
my both(c: [tick] _) = catch c:
    tick::next(), r -> both(r 1) + both(r 2)
    v -> v
both(f 10)";
    assert_eq!(number(resumed), "120");
    let mismatch = r#"my f z =
    my k = \x -> x + z
    my go i = if i == 0: 0 else: k "a" + go(i-1)
    go 3
f 1"#;
    let error = Prelude::standard()
        .unwrap()
        .compile_script(mismatch.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

const PAYLOAD: &str = "my value o = case o:
    :some x -> x
    :none -> 1
";

#[test]
fn a_structural_tag_passes_through_a_recursion() {
    for (src, expected) in [
        (
            "my go(n, o) = if n == 0: 1 else: go(n-1, o)\ngo(3, :foo)",
            "1",
        ),
        (
            "my go(n, o, acc) = if n == 0: acc else: go(n-1, o, acc + value o)\ngo(3, :some 2, 0)",
            "6",
        ),
        // The tag stays, but its payload changes in every activation.
        (
            "my go(n, o) = if n == 0: value o else: go(n-1, :some (value o * 2))\ngo(3, :some 5)",
            "40",
        ),
        (
            "my go(n, (s, t)) = if n == 0: 0 else: value s + t + go(n-1, (:some (value s + 1), t))
go(3, (:some 1, 5))",
            "21",
        ),
        // Selected at run time. The recursion passes on the same table.
        (
            "my go(n, o) = if n == 0: value o else: go(n-1, o)
my start c = if c: :some 7 else: :none
10 * go(3, start (1 == 1)) + go(3, start (1 == 2))",
            "71",
        ),
    ] {
        let src = format!("{PAYLOAD}{src}");
        assert_eq!(number(&src), expected, "{src}");
    }
}

#[test]
fn a_new_structural_tag_is_not_mistaken_for_the_first_one() {
    for next in [":b", ":a 1", "if n == 2: :b else: :a"] {
        let src = format!(
            "my go(n, s) = if n == 0: 0 else: case s:
    :a -> 1 + go(n-1, {next})
    _ -> 10
go(3, :a)"
        );
        let error = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{src}"));
        assert!(matches!(error.cause, Cause::Unsupported(_)), "{error:?}");
    }
    // The payload of a kept tag is still checked against its use.
    let src = format!(
        "{PAYLOAD}my go(n, o) = if n == 0: 0 else: value o + go(n-1, :some \"a\")\ngo(3, :some 1)"
    );
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .is_err()
    );
}

#[test]
fn recursive_list_returns_allocate_all_columns_before_the_first_call() {
    let src = "enum branch = tip | fork int int branch branch
pub showall t = case t:
    branch::tip -> []
    branch::fork x y l r -> showall l + [(x,y)] + showall r
my leaf x y = branch::fork x y branch::tip branch::tip
showall branch::tip
showall (branch::fork 3 4 (leaf 1 2) (leaf 5 6))";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [("showall".into(), Some("branch -> list (int, int)".into()))]
    );
    assert_eq!(roots(src), ["[]", "[(1, 2), (3, 4), (5, 6)]"]);
    assert_eq!(
        roots(
            "my rows n = if n==0: [] else: rows(n-1) + [{v:[n,n+1], k:n}]
(rows 2)[0].v[1]"
        ),
        ["2"],
    );
}

#[test]
fn recursive_columns_follow_each_instantiation_through_the_option_payload() {
    assert_eq!(
        roots(
            "my walk x n = if n==0: [] else: walk x (n-1) + [just (x,n)]
walk 7 2
walk [(5,6)] 2
walk (just 4) 2"
        ),
        [
            "[opt::just (7, 1), opt::just (7, 2)]",
            "[opt::just ([(5, 6)], 1), opt::just ([(5, 6)], 2)]",
            "[opt::just (opt::just 4, 1), opt::just (opt::just 4, 2)]",
        ]
    );
}

#[test]
fn recursive_returns_preserve_the_declared_item_and_arity() {
    let prelude = Prelude::standard().unwrap();
    let src = |item| {
        format!("my rows (n:int): list (int,int) = if n==0: [] else: rows(n-1) + [{item}]\nrows 2")
    };
    assert_eq!(roots(&src("(n,n)")), ["[(1, 1), (2, 2)]"]);
    for item in [r#"(n,"s")"#, "(n,n,n)"] {
        let wrong = src(item);
        for error in [
            prelude.inspect_script(wrong.as_str().into()).err(),
            prelude.compile_script(wrong.as_str().into()).err(),
        ] {
            assert_eq!(error.unwrap().cause, Cause::InconsistentTypes, "{wrong}");
        }
    }
}

#[test]
fn a_plain_enum_is_the_state_of_a_recursion() {
    let shapes = "enum shape = dot | circle float | rect float float
my go(n, s) = if n == 0: 0.0 else: case s:
    shape::dot -> 1.0 + go(n-1, shape::circle 2.0)
    shape::circle r -> r + go(n-1, shape::rect 3.0 4.0)
    shape::rect a b -> a * b + go(n-1, shape::dot)
";
    for (call, expected) in [
        ("go(4, shape::dot)", "16.0"),
        ("go(2, shape::rect 2.0 5.0)", "11.0"),
        (
            "go(1, if 1 == 1: shape::circle 9.0 else: shape::dot)",
            "9.0",
        ),
    ] {
        assert_eq!(number(&format!("{shapes}{call}")), expected, "{call}");
    }
    // The other member of the cycle owns the change of the tag.
    let light = "enum light = red | green | blue
my even(n, s) = if n == 0: s else: odd(n-1, case s:
    light::red -> light::green
    light::green -> light::blue
    light::blue -> light::red)
my odd(n, s) = if n == 0: s else: even(n-1, s)
my name s = case s:
    light::red -> 0
    light::green -> 1
    light::blue -> 2
";
    for (n, expected) in [(0, "0"), (2, "1"), (3, "2"), (5, "0")] {
        assert_eq!(
            number(&format!("{light}name(even({n}, light::red))")),
            expected,
            "{n}"
        );
    }
    // A tail jump keeps a long run within the same few activations.
    for (n, expected) in [(20000, "0"), (20001, "1")] {
        let src = format!(
            "enum st = off | on
my go(n, s) = if n == 0: s else: go(n-1, case s:
    st::off -> st::on
    st::on -> st::off)
case go({n}, st::off):
    st::off -> 0
    st::on -> 1"
        );
        assert_eq!(number(&src), expected, "{n}");
    }
    let queue = r#"enum op = inc | twice | word str
my run(xs, o, acc) = case xs:
    [] -> acc
    [x, ..rest] -> case o:
        op::inc -> run(rest, op::twice, acc + x)
        op::twice -> run(rest, op::word "k", acc * x)
        op::word s -> run(rest, op::inc, acc + (if s == "k": 100 else: 0))
run([1,2,3,4], op::inc, 0)"#;
    assert_eq!(number(queue), "106");
}

#[test]
fn a_parametric_enum_state_knows_the_layout_of_each_argument() {
    let src = r#"enum hold 'a 'b = none | left 'a | right 'b
my go(n, s, acc) = if n == 0: acc else: case s:
    hold::none -> go(n-1, hold::left n, acc + "n")
    hold::left x -> go(n-1, hold::right "z", acc + (if x == 5: "l" else: "?"))
    hold::right y -> go(n-1, hold::none, acc + y)
"#;
    assert_eq!(
        number(&format!("{src}go(6, hold::none, \"\")")),
        "\"n?zn?z\""
    );
    assert_eq!(number(&format!("{src}go(2, hold::left 5, \"\")")), "\"lz\"");
    // A function has its own code and no register. Keep its tag static.
    let function = r"enum hold 'a = none | keep 'a
my go(n, s) = case s:
    hold::keep f -> f n
    hold::none -> if n == 0: 0 else: go(n-1, hold::none)
(go(3, hold::none), go(3, hold::keep (\x -> x + 1)))";
    assert_eq!(number(function), "(0, 4)");
}

#[test]
fn a_resumed_state_keeps_its_own_payload() {
    let src = "act tick:
    our next: () -> int
enum st = idle | busy int
my go(n, s) = if n == 0: 0 else: case s:
    st::idle -> go(n-1, st::busy (tick::next())) + 1
    st::busy k -> k * 10 + go(n-1, st::idle)
my both(c: [tick] _) = catch c:
    tick::next(), r -> both(r 1) + both(r 2)
    v -> v
both(go(4, st::idle))";
    assert_eq!(number(src), "128");
    let mismatch = "enum st = a | b int
my go(n, s) = if n == 0: 0 else: case s:
    st::a -> go(n-1, st::b \"x\")
    st::b k -> k + go(n-1, st::a)
go(4, st::a)";
    let error = Prelude::standard()
        .unwrap()
        .compile_script(mismatch.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

#[test]
fn a_local_recursion_resumes_the_continuation_of_its_arm() {
    let amb = "act amb:\n    our pick: int -> int\n";
    let count = |arm: &str, value: &str, action: &str| {
        format!(
            "{amb}my count(c: [amb] _) = catch c:\n    amb::pick n, k ->\n{arm}\n    v -> {value}\ncount({action})"
        )
    };
    let two = "amb::pick 3 * 10 + amb::pick 2";
    for (arm, value, action, expected) in [
        // A tail jump, a fresh window, and a jump that resumes last.
        (
            "        my go(i, acc) = if i == n: acc else: go(i+1, acc + count(k i))\n        go(0, 0)",
            "1",
            two,
            "6",
        ),
        (
            "        my go i = if i == n: 0 else: count(k i) + go(i+1)\n        go 0",
            "v",
            two,
            "63",
        ),
        (
            "        my go i = if i == n: count(k i) else: go(i+1)\n        go 0",
            "v",
            two,
            "32",
        ),
        // The other handler does not resume, so the rest stays bare.
        (
            "        my go(i, acc) = if i == n: acc else: go(i+1, acc + k i)\n        go(0, 0)",
            "v",
            "amb::pick 3",
            "3",
        ),
        (
            "        my go(i, acc) = if i == n: acc else: go(i+1, acc + count(k i))\n        go(0, [])",
            "[v]",
            two,
            "[0, 1, 10, 11, 20, 21]",
        ),
    ] {
        let src = count(arm, value, action);
        assert_eq!(number(&src), expected, "{src}");
    }
    // The recursion outlives its arm and still names the same resumption.
    let escaped = format!(
        r"{amb}my run(c: [amb] _) = catch c:
    amb::pick n, k ->
        my go i = if i == n: 0 else: k i + go(i+1)
        go
    v -> \i -> v
(run(amb::pick 3)) 0"
    );
    assert_eq!(number(&escaped), "3");
}

#[test]
fn a_resumption_meets_the_handlers_around_each_activation() {
    // From i = 1 on, k runs under the inner handler. It takes a request
    // only when the annotation of run lets it see out.
    for (row, expected) in [("[amb]", "13"), ("[amb, out]", "1001")] {
        for arm in [
            // The unrolled sum has no recursion to compare with.
            "k 0 + (catch k 1:\n            out::tick t, q -> 1000\n            v -> v)",
            "\n        my go i = if i == n: 0 else:\n            my r = k i\n            my s = catch go(i+1):\n                out::tick t, q -> 1000\n                v -> v\n            r + s\n        go 0",
        ] {
            let src = format!(
                r"act amb:
    our pick: int -> int
act out:
    our tick: int -> int
my prog u =
    my a = amb::pick 2
    my t = out::tick a
    a * 10 + t
my run(c: {row} _) = catch c:
    amb::pick n, k -> {arm}
    v -> v
my top(c: [out] _) = catch c:
    out::tick t, q -> top(q (t+1))
    v -> v
top(run(prog ()))"
            );
            assert_eq!(number(&src), expected, "{src}");
        }
    }
}

#[test]
fn recursive_any_rows_preserve_the_tags_of_both_calls() {
    let src = r"my walk (n:int): list any = if n == 0: [] else:
    walk (n-1) + [if n == 1: n else: (n,[n])] + walk (n-1)
my xs=walk 2
my ys=walk 1
(xs,ys,walk 0,xs[1],xs.map (\x -> x))";
    assert_eq!(
        roots(src),
        ["([1, (2, [2]), 1], [1], [], (2, [2]), [1, (2, [2]), 1])"]
    );
}

#[test]
fn a_forwarded_any_row_survives_a_list_pattern() {
    let src = r"my walk (n:int): list any =
    if n == 0: [0]
    else:
        my ys=walk(n-1)
        case ys:
            [v, .._] -> [v,just (n,n+1)]
            _ -> []
walk 3";
    assert_eq!(roots(src), ["[0, opt::just (3, 4)]"]);

    let bad = r"my walk (n:int): list any = if n == 0: [] else: walk(n-1)+[(n,n)]
my xs=walk 2
xs[0].0";
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn recursive_any_rows_can_include_the_scalar_used_for_the_stop_test() {
    let src = "my walk (n:int):list any =
    if n==0: []
    else: walk(n-1) + [if n==2: n else: [n]]
walk 3";
    assert_eq!(roots(src), ["[[1], 2, [3]]"]);
}

#[test]
fn a_recursive_reader_returns_a_callable_at_each_depth() {
    let src = r"my split_reader levels (xs:list float) =
    if levels == 0:
        \k t -> xs[k]+t
    else:
        my lower = split_reader (levels-1) xs
        \k t -> lower k t
my read = split_reader 2 [7.0]
say: read 0 2.0
my second=split_reader(3,[9.0,5.0])
my first=second 0
my last=second 1
(first 2.0,last 2.0,first 5.0,read 0 1.0)";
    let mut out = Vec::new();
    let values = compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, b"9.0\n");
    assert_eq!(values.last().unwrap(), "(11.0, 7.0, 14.0, 8.0)");
    let bad = format!("{src}\nlast \"bad\"");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn a_returned_function_moves_the_closure_and_arguments_together() {
    let src = |n| {
        format!(
            r"my swap (n:int)=
    if n==0: (\x -> \y -> (x,y))
    else:
        my lower=swap(n-1)
        \x y -> lower y x
my f=swap {n}
f 4 7"
        )
    };
    let even = compile(&src(200));
    let odd = compile(&src(2001));
    assert_eq!(even.control_words(), odd.control_words());
    assert_eq!(even.run(&mut Vec::new(), 4096).unwrap(), ["(4, 7)"]);
    assert_eq!(odd.run(&mut Vec::new(), 4096).unwrap(), ["(7, 4)"]);
}

#[test]
fn a_recursive_body_can_call_its_predecessor_before_returning() {
    let src = r"my f (n:int)=
    if n==0: (\x -> x+1)
    else:
        my lower=f(n-1)
        my a=lower n
        my b=lower (n-1)
        \x -> a+b+x
my g=f 3
(g 4, g 0)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(27, 23)"]
    );
}

#[test]
fn a_recursive_body_can_save_a_partial_application_for_the_next_closure() {
    let src = r"my f (n:int)=
    if n==0: (\x y z -> x+y-z)
    else:
        my lower=f(n-1)
        my a=lower n
        \x y z -> (a x z) - y
my g=f 3
g 4 3 2";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["-9"]);
}

#[test]
fn effects_in_supplied_arguments_happen_once_before_the_returned_body() {
    let src = r"my f (n:int)=
    if n==0: (\x y -> {say 0; x-y})
    else:
        my lower=f(n-1)
        \x y -> {say n; lower y x}
my h=f 3
my p=h {say 101; 4}
say 102
say: p {say 103; 3}";
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, b"101\n102\n103\n3\n2\n1\n0\n-1\n");
}

#[test]
fn a_call_before_the_table_is_complete_keeps_its_source_order() {
    let src = r"my f (n:int)=
    if n==0: (\x -> {say x; x+1})
    else:
        my lower=f(n-1)
        say n+10
        my v=lower n
        say n+20
        \x -> {say n+30; v+x}
my h=f 3
say: h 4";
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, b"11\n1\n21\n12\n31\n22\n13\n32\n23\n33\n11\n");
}

#[test]
fn the_handler_at_the_returned_call_receives_the_effect() {
    let src = r"act ask:
    our load: () -> int
my f (n:int)=
    if n==0: (\x -> ask::load()+x)
    else:
        my lower=f(n-1)
        \x -> lower (x+1)
my h=f 2";
    let handled = format!("{src}\ncatch (h 4):\n    ask::load(), k -> k 5");
    assert_eq!(compile(&handled).run(&mut Vec::new(), 128).unwrap(), ["11"]);
    let unhandled = format!("{src}\nh 4");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(unhandled.into())
        .err()
        .unwrap();
    assert!(matches!(error.cause, Cause::Unhandled(_)));
}

#[test]
fn returned_identities_specialize_the_nonscalar_result_at_each_call() {
    let src = r"my f (n:int)=
    if n==0: (\x -> x)
    else:
        my lower=f (n-1)
        \x -> lower x
(f 3 (1,2),f 2 [1,2,3],f 1 true)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["((1, 2), [1, 2, 3], true)"]
    );
}

#[test]
fn a_partial_reader_returns_nested_data_from_the_selected_argument() {
    let src = r"my f (n:int)=
    if n==0: (\seed x -> [just x,nil])
    else:
        my lower=f (n-1)
        \seed x -> lower seed x
my reader=f 3 99
reader {say 1; (2,3)}";
    let mut out = Vec::new();
    let results = compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, b"1\n");
    assert_eq!(results, ["[opt::just (2, 3), opt::nil]"]);
}

#[test]
fn a_predecessor_can_return_several_values_before_its_caller_returns() {
    let src = r"my f (n:int)=
    if n==0: (\x -> (x,x+1))
    else:
        my lower=f(n-1)
        my (l,r)=lower n
        \x -> (r,l+x)
my h=f 3
h 4";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["(5, 7)"]);
}

#[test]
fn a_predecessor_returning_unit_performs_its_effect_once() {
    let src = r"my f (n:int)=
    if n==0: (\x -> {say x; ()})
    else:
        my lower=f(n-1)
        lower n
        \x -> {say n; ()}
my h=f 2
h 3";
    let mut out = Vec::new();
    assert_eq!(compile(src).run(&mut out, 128).unwrap(), ["()"]);
    assert_eq!(out, b"1\n1\n2\n");
}

#[test]
fn a_fold_and_a_mutable_loop_can_wrap_an_indexed_reader() {
    for build in [
        r"my build n=(0..<n).fold leaf: \child _ -> \ys -> \k t -> child ys k t",
        r"my build n=
    my $f=leaf
    for i in 0..<n:
        my child= $f
        &f= \ys -> \k t -> child ys k t
    $f",
    ] {
        let src = |n| {
            format!(
                r"my leaf (xs:list float)=\k t -> xs[k]+t
{build}
my f=build {n}
f [7.0] 0 2.0"
            )
        };
        let empty = compile(&src(0));
        let wrapped = compile(&src(43));
        assert_eq!(empty.control_words(), wrapped.control_words());
        for script in [empty, wrapped] {
            assert_eq!(script.run(&mut Vec::new(), 1024).unwrap(), ["9.0"]);
        }
    }
}

#[test]
fn a_fold_can_retain_an_earlier_function_or_forward_a_whole_tuple() {
    let src = r"my leaf x=x
my f=(0..<3).fold leaf: \child i -> if i==1: child else: (\x -> (child x)+i)
f 3";
    assert_eq!(roots(src), ["5"]);
    let identity = r"my g=(0..<4).fold (\x -> x): \child _ -> \v -> child v
g (1,2)";
    assert_eq!(roots(identity), ["(1, 2)"]);
}

#[test]
fn a_call_within_the_loop_sees_the_current_function_and_its_captures() {
    let src = r"my leaf x=x
my $f=leaf
for i in 0..<3:
    my child= $f
    say (child 7)
    &f = \x -> (child x) + i
$f 7";
    let mut out = Vec::new();
    assert_eq!(compile(src).run(&mut out, 128).unwrap(), ["()", "10"]);
    assert_eq!(out, b"7\n7\n8\n");
}

#[test]
fn copying_stored_functions_around_a_cycle_preserves_each_tag() {
    let src = r"my a x=x+1
my b x=2*x
my c x=x-3
my $f=a
my $g=b
my $h=c
for i in 0..<5:
    my u= $f
    &f= $g
    &g= $h
    &h= u
    say ($f 7,$g 7,$h 7)
($f 7,$g 7,$h 7)";
    let mut out = Vec::new();
    assert_eq!(
        compile(src).run(&mut out, 128).unwrap(),
        ["()", "(4, 8, 14)"]
    );
    assert_eq!(
        out,
        b"(14, 4, 8)\n(4, 8, 14)\n(8, 14, 4)\n(14, 4, 8)\n(4, 8, 14)\n"
    );
}

#[test]
fn successive_loops_leave_the_saved_functions_intact() {
    let src = r"my leaf x=x
my $f=leaf
my old= $f
for i in 0..<3:
    my child= $f
    &f = \x -> (child x) + i
my snap= $f
for i in 1..<4:
    my child= $f
    &f = \x -> 2*(child x)+i
(old 3,snap 3,$f 3)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["()", "()", "(3, 6, 59)"]
    );
}

#[test]
fn a_loop_cannot_hide_a_bad_call_or_export_its_control_operations() {
    let prelude = Prelude::standard().unwrap();
    let bad = r"my leaf (x:int):int=x
my $f=leaf
for i in 0..<3:
    &f = \(x:str) -> 9
$f 3";
    assert!(prelude.compile_script(bad.into()).is_err());
    for op in ["last", "next", "redo"] {
        let src = format!(
            r"my leaf x=x
my $f=leaf
for i in 0..<3:
    my child= $f
    &f = \x -> {{{op}; child x}}
$f 7"
        );
        let error = prelude.compile_script(src.into()).err().unwrap();
        assert!(
            matches!(error.cause, Cause::Unhandled(_)),
            "{op}: {error:?}"
        );
    }
}

#[test]
fn a_fold_can_build_a_chain_of_readers_returning_readers() {
    let src = r"my leaf x = \k -> x+k
my split child x= \k -> child x k+1
my make=(0..<3).fold leaf: \child _ -> \ys -> split child ys
make 7 1";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["11"]);
}

#[test]
fn a_recursive_producer_runs_once_per_supplied_prefix() {
    let src = r"my f (n:int)=
    if n==0: (\x -> {say 71; \y -> {say 75; x-y}})
    else:
        my lower=f (n-1)
        \x -> {say (200+n); \y -> {say n; lower y x}}
my h=f 2
my t=h {say 103;8}
say 104
say: t {say 105;3}
say: t {say 106;6}";
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(
        out,
        b"103\n202\n104\n105\n2\n201\n1\n71\n75\n5\n106\n2\n201\n1\n71\n75\n2\n"
    );
}

#[test]
fn curried_calls_preserve_effects_between_two_returned_stages() {
    let src = r"my f (n:int)=
    if n==0: (\x -> {say 71; \y -> {say 72; \z -> (x+y)+z}})
    else:
        my lower=f(n-1)
        \x -> {say (10+n); \y -> {say (n+20); \z -> lower z x y}}
my h=f 2
h 3 5 7";
    let mut out = Vec::new();
    assert_eq!(compile(src).run(&mut out, 128).unwrap(), ["15"]);
    assert_eq!(out, b"12\n22\n11\n21\n71\n72\n");
}

#[test]
fn a_recursive_call_can_resupply_structured_and_unit_arguments() {
    for (param, arg, next, body, expected) in [
        ("x", "[6,7]", "x y", "x[0]-y", "3"),
        ("x", "(6,7)", "x y", "x.0-y", "3"),
        ("x", "{a:6,b:7}", "x y", "x.a-y", "3"),
        ("()", "()", "() y", "y+1", "4"),
    ] {
        let src = format!(
            r"my f (n:int)=
    if n==0: (\{param} -> {{say 71; \y -> {body}}})
    else:
        my lower=f(n-1)
        \{param} -> {{say n; \y -> lower {next}}}
my h=f 3
h {arg} 3"
        );
        let mut out = Vec::new();
        assert_eq!(compile(&src).run(&mut out, 128).unwrap(), [expected]);
        assert_eq!(out, b"3\n2\n1\n71\n");
    }
}

#[test]
fn multiple_resumes_restore_the_right_closure_between_producers() {
    let src = r"act ask:
    our load: () -> int
my f (n:int)=
    if n==0: (\x -> {my c=ask::load(); \y -> x+y+c})
    else:
        my lower=f(n-1)
        \x -> {my c=ask::load(); \y -> lower (y+c) x}
my h=f 3";
    for (arm, expected) in [
        ("15", "15"),
        ("run(k 7)", "37"),
        ("run(k 1)+run(k 2)", "240"),
    ] {
        let test = format!(
            "{src}\nmy run(c: [ask] _) = catch c:\n    ask::load(), k -> {arm}\n    v -> v\nrun(h 6 3)"
        );
        assert_eq!(
            compile(&test).run(&mut Vec::new(), 4096).unwrap(),
            [expected]
        );
    }
    let prelude = Prelude::standard().unwrap();
    for body in [
        "h 6 3",
        "catch (h 6 3):\n    ask::load(), k -> k 7",
        "my t=h 6\ncatch (t 3):\n    ask::load(), k -> 15",
    ] {
        let input = format!("{src}\n{body}");
        let error = prelude.compile_script(input.into()).err().expect(body);
        assert!(
            matches!(error.cause, Cause::Unhandled(_)),
            "{body}: {error:?}"
        );
    }
}

#[path = "script_tail/forwarded.rs"]
mod forwarded;
