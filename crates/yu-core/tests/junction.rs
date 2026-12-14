#![cfg(feature = "syntax")]
//! §5.9. The same script can be run again after exits and failed choices.
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{RunError, Script},
};

fn compile(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

fn roots(src: &str) -> Vec<String> {
    compile(src).run(&mut Vec::new(), 32).unwrap()
}

fn output(src: &str) -> String {
    let code = compile(src);
    let mut out = Vec::new();
    code.run(&mut out, 32).unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn numbered_and_playground_examples() {
    for src in [
        include_str!("../../../examples/07_junction.yu"),
        include_str!("../../../examples/playground/junction.yu"),
    ] {
        assert_eq!(output(src), "1\n");
    }
}

#[test]
fn second_alternative_reinstalls_intervening_handlers() {
    // The first answer exits through p's value arm. The second needs
    // the same p again, including its resumption and its return path.
    let src = r#"act p:
    our get: () -> bool
my test () = catch (case junction::or(): true -> false, false -> p::get()):
    p::get(), k -> k true
    x -> x
if test(): 1 else: 0"#;
    assert_eq!(roots(src), ["1"]);
}

#[test]
fn nested_quantification_in_order_including_empty_inputs() {
    let lists: [&[i32]; 6] = [&[], &[1], &[2], &[2, 1], &[1, 2, 3], &[3, 4, 4]];
    let mut program = String::new();
    let mut expected = Vec::new();
    for xs in lists {
        for ys in lists {
            program.push_str(&format!("if all {xs:?} < any {ys:?}: true else: false\n"));
            expected.push(xs.iter().all(|x| ys.iter().any(|y| x < y)).to_string());
            program.push_str(&format!("if any {xs:?} < all {ys:?}: true else: false\n"));
            expected.push(xs.iter().any(|x| ys.iter().all(|y| x < y)).to_string());
        }
    }
    assert_eq!(roots(&program), expected);
}

#[test]
fn condition_boundaries_are_independent_and_lazy() {
    for (src, result) in [
        ("any [] or any [false,true]", "true"),
        ("all [] and any []", "false"),
        ("not (any [])", "true"),
        ("not (all [false,true])", "true"),
        ("true or (builtin::abort \"no\")", "true"),
        ("false and (1 / 0 > 0)", "false"),
        ("if 1 / any [1,0] > 0: 1 else: 2", "1"),
        ("if 1 / all [-1,0] > 0: 1 else: 2", "2"),
        ("if all [] > (builtin::abort \"no\"): 7 else: 8", "7"),
        ("junction::junction: any [false,true]", "true"),
    ] {
        assert_eq!(roots(src), [result], "{src}");
    }
    let p = compile("if 1 / any [-1,0] > 0: 1 else: 2");
    assert!(matches!(
        p.run(&mut Vec::new(), 32),
        Err(RunError::Abort(_))
    ));
}

#[test]
fn de_morgan_preserves_forcing_and_side_effects() {
    for a in ["any []", "all []", "any [true,false]", "all [true,false]"] {
        let b = "({ say 42; any [false, true] })";
        for (op, dual) in [("and", "or"), ("or", "and")] {
            let source = output(&format!("say: not ({a} {op} {b})"));
            let dual = output(&format!("say: (not ({a})) {dual} (not ({b}))"));
            assert_eq!(source, dual);
        }
    }
}

#[test]
fn choice_encloses_the_entire_remaining_computation() {
    let p = compile("say: if ({ my x = any [1,2,3]; say x; x > 1 }): true else: false");
    for _ in 0..2 {
        let mut out = Vec::new();
        p.run(&mut out, 1).unwrap();
        assert_eq!(out, b"1\n2\ntrue\n");
    }
    assert_eq!(
        roots("my f x = not x\nif f (any [true,false]): 1 else: 0"),
        ["1"]
    );
    assert_eq!(
        roots("my pick xs = any xs\nif pick [false,true]: 1 else: 0"),
        ["1"]
    );
    assert_eq!(roots("my any xs = false\nif any [true]: 0 else: 1"), ["1"]);
}

#[test]
fn continuation_rolls_back_local_state_but_shares_outer_state() {
    let outer = "say: { my $n = 0; my b = if ({ my x = any [1,2,3]; &n = $n + 1; x == 2 }): 1 else: 0; (b, $n) }";
    assert_eq!(output(outer), "(1, 2)\n");
    let inner = "if ({ my $n = 0; my x = any [1,2,3]; &n = $n + 1; $n > 1 }): true else: false";
    assert_eq!(roots(inner), ["false"]);
    // A loop revisits the same instruction and overwrites its earlier slots.
    let looped = "if ({ my $n = 0; for x in 1..2: &n = $n + (any [1,2]); $n == 4 }): 1 else: 0";
    assert_eq!(roots(looped), ["1"]);
    let escape = "say: sub: { if ({ my x = any [1,2,3]; return x; false }): return 7; 99 }";
    assert_eq!(output(escape), "1\n");
}

#[test]
fn redo_at_the_first_condition_instruction_abandons_its_pending_choice() {
    // First evaluation exits immediately. The second tries both elements.
    let src = "my $n = 0
for i in 1..1: if ({ my x = any [1,2]; &n = $n + 1; if $n == 1: redo; false }): say 7
$n";
    assert_eq!(roots(src), ["()", "3"]);
}

#[test]
fn list_source_is_a_snapshot_and_iteration_does_not_expand_the_body() {
    let src = "my $x = [3,4,5]\nfor i in $x: { say i; &x[1] = 6 }\n$x";
    assert_eq!(roots(src), ["()", "[3, 6, 5]"]);
    assert_eq!(output(src), "3\n4\n5\n");
    assert_eq!(output("for x in []: say x"), "");
    let small = compile("if any 1.. == 1: 7 else: 0");
    let large = compile("if any 1.. == 10000: 7 else: 0");
    assert_eq!(small.control_words(), large.control_words());
    assert_eq!(large.run(&mut Vec::new(), 1).unwrap(), ["7"]);
}

#[test]
fn comparisons_forward_requests_and_dead_operands_are_checked() {
    for src in ["any [1] < 2", "if true: any [false] else: true"] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert!(matches!(err.cause, Cause::Unhandled(_)), "{err:?}");
        assert!(!src[err.range].trim().is_empty());
    }
    for src in [
        "false and unknown",
        "true or 42",
        "if any [1, true] < 2: 1 else: 0",
        "if all [7]: 0 else: 1",
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(src.into())
                .is_err(),
            "{src}"
        );
    }
}

#[test]
fn joined_tags_only_read_the_selected_arm() {
    assert_eq!(
        roots("if true: 1 else: \"x\"\ncase false: true -> 1, false -> \"x\""),
        ["1", "\"x\""]
    );
    assert_eq!(
        roots("if false: (1, true) else: (false, 2)"),
        ["(false, 2)"]
    );
    assert_eq!(
        output("say: if true: ({ say 3; 1 }) else: ({ say 8; false })"),
        "3\n1\n"
    );
}

#[test]
fn library_reinstallation_and_specialized_choices_agree() {
    let mut src = String::new();
    for test in [
        "junction::or()",
        "junction::and()",
        "junction::ret true",
        "junction::ret false",
        "any []",
        "all []",
        "any [false,true]",
        "all [true,false]",
        "all [1,2] < any [1,2,3]",
        "any [2,3] < all [1,2]",
    ] {
        src.push_str(&format!(
            "junction::junction: {test}\nif {test}: true else: false\n"
        ));
    }
    let code = compile(&src);
    for _ in 0..2 {
        let actual = code.run(&mut Vec::new(), 64).unwrap();
        assert_eq!(actual.len(), 20);
        for [library, implicit] in actual.as_chunks::<2>().0 {
            assert_eq!(library, implicit, "{src}");
        }
    }
    // Only an inner arm for this very operation intercepts the send.
    assert_eq!(
        roots(
            "our f () = if (catch junction::or(): junction::or(), k -> k false): 1 else: 2
our g () = if (catch junction::or(): junction::and(), k -> k true): 1 else: 2
f()
g()"
        ),
        ["2", "1"]
    );
}

#[test]
fn a_missed_clause_and_a_shallow_suffix_return_to_the_enclosing_test() {
    let src = "if (catch junction::or(): junction::or(), k if false -> k false): 1 else: 2
if (catch junction::ret true: junction::ret false, _ -> false): 1 else: 2
if (catch junction::or(): junction::or(), k -> junction::or()): 1 else: 2
if (catch ({ my a = junction::or(); junction::or() }): junction::or(), k -> k true): 1 else: 2
if (catch junction::ret true: junction::or(), k -> k false): 1 else: 2
if (catch junction::or(): junction::or(), k -> k false): 1 else: 2
if (catch junction::ret false: junction::ret true, _ -> true): 1 else: 2";
    assert_eq!(roots(src), ["1", "1", "1", "1", "1", "2", "2"]);
    // A nested explicit method handles the choice before the negation.
    assert_eq!(
        roots("not ((junction::or()).junction)\nnot (junction::junction: junction::or())"),
        ["false", "false"]
    );
}
