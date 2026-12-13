#![cfg(feature = "syntax")]
//! The recursive handler and the delayed append are ordinary Yulang code.
use yu_core::effect::nominal::syntax::{Prelude, script::Script};

const PROGRAM: &str = include_str!("../../../examples/playground/msplit.yu");

fn compile(source: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}: {e:?}"))
}

fn observe(code: &Script) -> String {
    let mut out = Vec::new();
    code.run(&mut out, 16).unwrap();
    String::from_utf8(out).unwrap()
}

fn take(count: usize) -> String {
    let (head, _) = PROGRAM.split_once("my second").unwrap();
    let mut source = head.to_owned();
    let mut last = "first".to_owned();
    for i in 2..=count {
        source.push_str(&format!("my part{i} = case {last}:\n    :none -> :none\n    :some (_, rest) -> msplit(rest())\nsay (values part{i})\n"));
        last = format!("part{i}");
    }
    source
}

#[test]
fn left_first_order_and_exhaustion_without_duplicating_every_consumer() {
    let sizes: Vec<_> = (1..=5).map(|n| compile(&take(n)).control_words()).collect();
    // One more identical consumer must not duplicate the entire prefix.
    assert!(
        sizes.windows(3).all(|w| w[2] - w[1] <= w[1] - w[0]),
        "{sizes:?}"
    );
    assert_eq!(observe(&compile(&take(5))), "[11]\n[12]\n[21]\n[22]\n[]\n");
    let deeper = take(9).replace("digit()*10 + digit()", "digit()*100 + digit()*10 + digit()");
    assert_eq!(
        observe(&compile(&deeper)),
        "[111]\n[112]\n[121]\n[122]\n[211]\n[212]\n[221]\n[222]\n[]\n"
    );
}

#[test]
fn demanding_the_same_rest_twice_does_not_rerun_the_prefix() {
    let mut source = PROGRAM.replace(
        "digit()*10 + digit()",
        "{say 5; my a=search::pick(); say a; if a: 1 else: 2}",
    );
    let again = source[source.find("my second").unwrap()..].replace("second", "again");
    source.push_str(&again);
    assert_eq!(
        observe(&compile(&source)),
        "5\ntrue\n[1]\nfalse\n[2]\nfalse\n[2]\n"
    );
    let (head, _) = PROGRAM.split_once("my second").unwrap();
    let lazy = head.replace(
        "digit()*10 + digit()",
        "if search::pick(): 3 else: builtin::abort \"unused\"",
    );
    assert_eq!(observe(&compile(&lazy)), "[3]\n");
}

#[test]
fn failure_falls_through_and_clause_order_does_not_control_inference() {
    let left = "if search::pick(): search::reject() else: digit()";
    let source = PROGRAM.replace("digit()*10 + digit()", left);
    assert_eq!(observe(&compile(&source)), "[1]\n[2]\n");
    let swapped = source
        .replace("    search::reject(), _ -> :none\n", "")
        .replace(
            "    x -> :some (x, empty)",
            "    x -> :some (x, empty)\n    search::reject(), _ -> :none",
        );
    assert_eq!(observe(&compile(&swapped)), "[1]\n[2]\n");
    let none = PROGRAM.replace("digit()*10 + digit()", "search::reject()");
    assert_eq!(observe(&compile(&none)), "[]\n[]\n");
}

#[test]
fn loop_count_does_not_specialize_the_dispatch_table() {
    let script = |n| {
        compile(&PROGRAM.replace(
            "digit()*10 + digit()",
            &format!("{{my $n=0; for x in 1..{n}: &n=$n*10+digit(); $n}}"),
        ))
    };
    let many = script(64);
    assert_eq!(many.control_words(), script(1).control_words());
    assert_eq!(
        observe(&many),
        format!("[{}1]\n[{}2]\n", "1".repeat(63), "1".repeat(63))
    );
}

#[test]
fn pending_arithmetic_cannot_be_discarded_as_a_tail_call() {
    let src = PROGRAM.replace("left() else: right()", "left()+1 else: right()");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .is_err()
    );
}
