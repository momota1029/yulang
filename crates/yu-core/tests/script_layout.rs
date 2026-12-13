#![cfg(feature = "syntax")]
//! Result layouts flow through call destinations, joins, and resumed
//! registers. Element constraints and value restriction still apply.
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{RunError, Script},
};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut out = Vec::new();
    let roots = code.run(&mut out, 32).unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn two_undecided_operands_specialize_independently_per_call() {
    let src = r#"my grow n x = if n==0: x else:
    my v = grow (n-1) x
    say v
    if n==1: v else: v+v
grow 3 [1]
grow 3 1
grow 3 "ab""#;
    let (roots, trace) = run(src);
    assert_eq!(roots, ["[1, 1, 1, 1]", "4", r#""abababab""#]);
    assert_eq!(trace, "[1]\n[1]\n[1, 1]\n1\n1\n2\nab\nab\nabab\n");
    let reversed = src.replace("grow 3 [1]\ngrow 3 1", "grow 3 1\ngrow 3 [1]");
    assert_eq!(run(&reversed).0, ["4", "[1, 1, 1, 1]", r#""abababab""#]);
}

#[test]
fn independently_suspended_operands_keep_left_to_right_order() {
    let fib = "my fib n = if n<2: [n] else: fib(n-1)+fib(n-2)\nfib 5";
    assert_eq!(run(fib).0, ["[1, 0, 1, 1, 0, 1, 0, 1]"]);
    let mixed = r#"my down n = if n==0: ["end"] else: [n]+down(n-1)
down 3"#;
    assert_eq!(run(mixed).0, [r#"[3, 2, 1, "end"]"#]);
    assert!(compile(&mixed.replace("down 3", "my bad: list int = down 3")).is_err());
}

#[test]
fn layout_cannot_be_both_a_scalar_and_a_sequence() {
    for src in [
        "my f n = if n==0: 1 else: [n]+f(n-1)\nf 0",
        "my f n = if n==0: [1] else: [f(n-1),2]\nf 0",
        "my f n xs = if n==0: xs else: f (n-1) 1\nf 0 []",
        "my f n = if n==0: [] else:\n    my xs=f(n-1)\n    my y:int=xs\n    [n]+xs\nf 0",
    ] {
        let d = compile(src).err().unwrap();
        assert!(matches!(d.cause, Cause::InconsistentTypes), "{src}: {d:?}");
    }
}

#[test]
fn one_weak_element_center_survives_aliases_and_late_selection() {
    let src = r"my f n = if n==0: [] else:
    my xs = f (n-1)
    my ys = xs
    my a: list int = xs
    my b: list str = ys
    xs
f 1";
    let d = compile(src).err().unwrap();
    assert!(matches!(d.cause, Cause::InconsistentTypes), "{d:?}");
    assert_eq!(run(&src.replace("list str", "list int")).0, ["[]"]);
    let fresh = r"my f n = if n==0: [] else:
    my a: list int = f(n-1)
    my b: list str = f(n-1)
    []
f 1";
    assert_eq!(run(fresh).0, ["[]"]);
    let converted = r"my make n = if n==0: [1] else:
    my x = make(n-1)
    my a: list float = x
    say x
    x
make 3";
    assert_eq!(
        run(converted),
        (
            vec!["[1.0]".to_string()],
            "[1.0]\n[1.0]\n[1.0]\n".to_string()
        )
    );
}

#[test]
fn list_arguments_rotate_without_unrolling_or_spending_depth() {
    let src = |n| format!("my go n xs ys = if n==0: xs else: go (n-1) ys xs\ngo {n} [1] [2]");
    let short = compile(&src(2)).unwrap();
    let long = compile(&src(10001)).unwrap();
    assert_eq!(short.control_words(), long.control_words());
    assert_eq!(long.run(&mut Vec::new(), 1).unwrap(), ["[2]"]);
    assert_eq!(short.run(&mut Vec::new(), 1).unwrap(), ["[1]"]);
    let grow = r"my rev n xs = if n==0: xs else: rev (n-1) ([n]+xs)
rev 10 []";
    assert_eq!(run(grow).0, ["[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]"]);
}

#[test]
fn pending_lists_support_index_update_copy_and_iteration() {
    let update = r"my make n = if n==0: [1] else:
    my $xs = make (n-1)
    &xs[0] = n
    $xs
make 3";
    assert_eq!(run(update).0, ["[3]"]);
    let sum = r"my make n = if n==0: [1] else:
    my xs = make (n-1)
    my $sum = 0
    for x in xs: &sum = $sum+x
    [$sum,n]
make 3";
    assert_eq!(run(sum).0, ["[4, 3]"]);
    let read = r"my make n = if n==0: [1] else:
    my xs = make (n-1)
    [xs[0]+1]
make 3";
    assert_eq!(run(read).0, ["[4]"]);
    let invalid = compile(&read.replace("[1]", "[]")).unwrap();
    assert!(matches!(
        invalid.run(&mut Vec::new(), 4),
        Err(RunError::Abort(_))
    ));
}

#[test]
fn replay_builds_a_fresh_suffix_with_the_same_prefix() {
    let src = include_str!("../../../examples/playground/recursive-lists.yu");
    assert_eq!(run(src).1, "[3, 2, 1, 42]\n[3, 2, 1, 88]\n");
    let short = compile(src).unwrap();
    let long = compile(&src.replace("collect 3", "collect 300")).unwrap();
    assert_eq!(short.control_words(), long.control_words());
    assert!(matches!(
        long.run(&mut Vec::new(), 32),
        Err(RunError::Timeout)
    ));
    let wrapped = r"act ask:
    our get: () -> int
my walk n = if n==0: [] else: [ask::get()] + walk (n-1)
my h(a: [ask] _) = catch a:
    ask::get(), k -> h(k 1) + h(k 2)
h (walk 3)";
    assert_eq!(
        run(wrapped).0,
        ["[1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2]"]
    );
}
