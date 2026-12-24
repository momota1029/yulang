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
