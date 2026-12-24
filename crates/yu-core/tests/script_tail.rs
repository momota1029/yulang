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
