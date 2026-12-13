#![cfg(feature = "syntax")]
//! Observe demand, including the order seen by an unrelated outer handler.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

const PROGRAM: &str = include_str!("../../../examples/playground/interleave.yu");

fn run(src: &str) -> (Vec<String>, String) {
    let code = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut writes = Vec::new();
    let roots = code
        .run(&mut writes, 16)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    (roots, String::from_utf8(writes).unwrap())
}

#[test]
fn a_finite_branch_is_not_starved() {
    assert_eq!(run(PROGRAM).1, "[0]\n[99]\n[1]\n");
    for (args, expected) in [
        ("empty (naturals 8)", "[8]\n[9]\n[10]\n"),
        ("(naturals 8) empty", "[8]\n[9]\n[10]\n"),
        ("(pure true) (pure false)", "[true]\n[false]\n[]\n"),
        ("(append (pure 7) (pure 7)) (pure 9)", "[7]\n[9]\n[7]\n"),
    ] {
        let input = PROGRAM.replace(r"(naturals 0) (\() -> 99)", args);
        assert_eq!(run(&input).1, expected);
    }
}

#[test]
fn the_same_remainder_replays_without_restarting_the_stream() {
    let input = PROGRAM
        .replace(
            "if search::pick(): n else: naturals (n + 1) ()",
            "{say n; if search::pick(): n else: naturals (n + 1) ()}",
        )
        .replace(r"(\() -> 99)", "(naturals 100)");
    let extra = input[input.find("my third").unwrap()..].replace("third", "again");
    assert_eq!(
        run(&format!("{input}\n{extra}")).1,
        "0\n[0]\n100\n[100]\n1\n[1]\n1\n[1]\n"
    );
}

#[test]
fn the_first_answer_does_not_evaluate_the_other_thunk() {
    let src = PROGRAM
        .split_once("my second")
        .unwrap()
        .0
        .replace(r"(\() -> 99)", r#"(\() -> builtin::abort "unused")"#);
    assert_eq!(run(&src).1, "[0]\n");
}

#[test]
fn resumes_keep_the_outer_log_handler_visible() {
    let library = PROGRAM.split_once("my naturals").unwrap().0;
    let src = format!(
        "{library}{}",
        r#"act log:
    our put: int -> ()
my capture(a: [log] _) = catch a: log::put n, k -> {say n;capture(k())}
my naturals n () = {log::put n; if search::pick(): n else: naturals (n + 1) ()}

my inspect () =
    my first = msplit(interleave (naturals 0) (naturals 100) ())
    my second = case first:
        :none -> :none
        :some (_, rest) -> msplit(rest())
    my third = case second:
        :none -> :none
        :some (_, rest) -> msplit(rest())
    my fourth = case third:
        :none -> :none
        :some (_, rest) -> msplit(rest())
    case fourth:
        :none -> 999
        :some (x,_) -> x
capture (inspect())"#
    );
    let (roots, trace) = run(&src);
    assert_eq!(roots, ["101"]);
    assert_eq!(trace, "0\n100\n1\n101\n");
    let naked = src.replace("capture (inspect())", "inspect()");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(naked.into())
        .err()
        .unwrap();
    assert!(matches!(error.cause, Cause::Unhandled(_)), "{error:?}");
}
