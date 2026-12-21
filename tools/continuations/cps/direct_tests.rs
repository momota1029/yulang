//! Differential checks of the specialized and generic entries of one body.
use super::lower::Analysis;
use super::{Code, Mode, Op, Stats, lower::Entry, source};
use yu_core::effect::nominal::syntax::Prelude;

fn compare(text: &str, expected: &[u8], direct_calls: usize) -> (Stats, Stats) {
    let (before, _, after) = compare_stages(text, expected, direct_calls);
    (before, after)
}

fn compare_stages(text: &str, expected: &[u8], direct_calls: usize) -> (Stats, Stats, Stats) {
    let lib = Prelude::standard().unwrap();
    let (script, input) = lib.compile_cps_input(text.into()).unwrap();
    assert_eq!(source::original(&script).unwrap(), expected);
    let previous = Code::with_analysis(&input, true, Analysis::Boundaries);
    let calls = Code::with_analysis(&input, true, Analysis::Calls);
    let packed = Code::with_analysis(&input, true, Analysis::Packed);
    let selected = Code::with_analysis(&input, true, Analysis::Selected);
    let direct = Code::from_input(&input, true);
    let guarded = Code::with_analysis(&input, false, Analysis::Guarded);
    assert_eq!(
        direct
            .source
            .iter()
            .zip(&direct.blocks)
            .filter(|(op, block)| {
                matches!(op, Op::App(..)) && matches!(block.entry, Entry::Direct)
            })
            .count(),
        direct_calls,
        "{text}"
    );
    // No dead labels after replacing an entry, even when later handlers
    // and joins move to smaller indices.
    assert!(
        direct
            .blocks
            .iter()
            .filter_map(|b| match b.entry {
                Entry::Then { join, .. } => Some(join),
                _ => None,
            })
            .eq(0..direct.joins.len())
    );
    let mut last = None;
    for mode in Mode::ALL {
        let run = |code: &Code<'_>| {
            let mut stats = Stats::default();
            assert_eq!(
                source::execute(code, &input, mode, &mut stats).unwrap(),
                expected
            );
            stats
        };
        let reference = run(&guarded);
        let before = run(&previous);
        let unpacked = run(&calls);
        let baseline = run(&packed);
        let after = run(&direct);
        let pure = run(&selected);
        for s in [&before, &unpacked, &baseline, &after, &pure] {
            assert_eq!(s.chosen, reference.chosen);
            assert_eq!(
                (s.captures, s.resumes),
                (reference.captures, reference.resumes)
            );
        }
        last = Some((before, pure, after));
    }
    last.unwrap()
}

#[test]
fn pure_calls_return_without_a_continuation() {
    for s in [
        include_str!("examples/repeated.yu"),
        include_str!("examples/relay.yu"),
    ] {
        let (before, after) = compare(s, b"36\n", 1);
        assert!(before.joins > 0);
        assert_eq!((after.joins, after.activations, after.crossings), (0, 0, 0));
        assert_eq!(after.direct, 1);
    }
}

#[test]
fn one_receiver_can_run_direct_and_resume_twice() {
    let (before, after, integrated) =
        compare_stages(include_str!("examples/mixed.yu"), b"14\n116\n", 1);
    assert_eq!((after.captures, after.resumes), (1, 2));
    assert!(before.activations > after.activations);
    assert_eq!(after.activations, 1);
    assert_eq!(integrated.activations, 0);
}

#[test]
fn unused_argument_evaluation_and_callback_body_are_distinct() {
    let src = r"act ask:
    our get: () -> int
our ignore h = 9
say (ignore (\x -> ask::get() + x))
say (catch (ignore (ask::get())): ask::get(), k -> k 7)";
    let (_, after) = compare(src, b"9\n9\n", 1);
    assert_eq!(after.captures, 1);
}

#[test]
fn possible_effects_survive_helpers_and_both_arms() {
    let src = r"act ask:
    our get: () -> int
our eval f = f 3
our relay h = eval h
my read x = x + ask::get()
my cb = if false: (\x -> x) else: (\x -> read x)
say (catch (relay cb): ask::get(), k -> k 4)";
    let (_, after) = compare(src, b"7\n", 0);
    assert_eq!((after.elided, after.captures), (1, 1));
    let (_, after) = compare(&src.replace("if false", "if true"), b"3\n", 0);
    assert_eq!((after.elided, after.captures), (1, 0));
}

#[test]
fn transitive_sends_must_still_test_handler_visibility() {
    let src = include_str!("examples/disjoint.yu").replace(
        "my add n = n + choice::right()",
        "my read x = x + choice::right()\nmy add n = read n",
    );
    let (before, after) = compare(&src, b"20\n", 0);
    assert_eq!((before.elided, after.elided), (0, 1));
    let conflict = src.replace("choice::right()", "choice::left()");
    let (_, after) = compare(&conflict, b"20\n", 0);
    assert_eq!((after.elided, after.activations), (0, 1));
}

// The helper chain ends at the identity. Its caller first enters an
// application of the callback. Include that offset in the depth bound.
#[test]
fn native_depth_counts_the_substituted_callback_and_saturates() {
    use super::{Term, V, Word};
    use Op::*;
    use yu_core::effect::nominal::syntax::script::cps::Input;
    for n in [29, 30, 256] {
        let mut ops = vec![Var(0), Lam(0)];
        let mut bindings = vec![1];
        for _ in 0..n {
            let i = ops.len();
            ops.extend([Var(1), Var(0), App(i, i + 1), Lam(i + 2)]);
            bindings.push(i + 3);
        }
        let i = ops.len();
        ops.extend([
            Var(0),
            Lit(Word::Unit),
            App(i, i + 1),
            Lam(i + 2),
            Var(0),
            App(i + 3, i + 4),
        ]);
        let site = i + 5;
        for rhs in bindings.into_iter().rev() {
            ops.push(LetE(rhs, ops.len() - 1));
        }
        let input = Input {
            graph: Term::new(ops).unwrap(),
            binaries: vec![],
            outputs: 0,
        };
        let code = Code::from_input(&input, true);
        assert_eq!(
            matches!(code.blocks[site].entry, Entry::Direct),
            n + 3 <= 32
        );
        let mut stats = Stats::default();
        assert!(matches!(
            code.run(Mode::Adaptive, &mut stats, 100_000),
            Ok(V::Leaf(Word::Unit))
        ));
    }
}

#[test]
fn integer_promotion_never_repeats_an_effectful_operand() {
    let text = r"act ask:
    our get: () -> int
our inc n = n + 1
our square n = n * n
our minus n = n - 1
say (catch (inc (ask::get())): ask::get(), k -> k 9223372036854775807)
say (inc 9223372036854775807)
say (square 4294967296)
say (minus (0 - 9223372036854775807 - 1))
say (9223372036854775808 > 9223372036854775807)
say ((square 4294967296) == 18446744073709551616)";
    let (_, after) = compare(text, b"9223372036854775808\n9223372036854775808\n18446744073709551616\n-9223372036854775809\ntrue\ntrue\n", 4);
    assert_eq!((after.captures, after.resumes), (1, 1));
}

#[test]
fn borrowed_slots_survive_sparse_capture_and_shadowing() {
    let src = r"my x = 19
my y = 23
my d = 10
our f y = x + d + y
our twice x = f (f x)
say (twice y)";
    let (_, after) = compare(src, b"81\n", 1);
    assert_eq!(after.direct, 1);
}

#[test]
fn choosing_a_closure_can_suspend_before_a_pure_body() {
    let src = r"act ask:
    our get: () -> bool
our eval f = f 3
say (catch (eval (if ask::get(): (\x -> x + 4) else: (\x -> x - 2))): ask::get(), k -> k true + k false)";
    let (_, after) = compare(src, b"8\n", 0);
    assert_eq!((after.captures, after.resumes), (1, 2));
}

#[test]
fn small_and_mixed_words_agree_with_arbitrary_precision() {
    use super::{Primitive::*, V, Value, Word};
    let num = |n: i64| V::Leaf(Word::Scalar(Value::Num(n.into())));
    let unpack = |v| match v {
        V::Small(n) => Value::Num(n.into()),
        V::Leaf(Word::Scalar(x)) => x,
        _ => panic!("expected scalar"),
    };
    let values = [i64::MIN, i64::MIN + 1, -1, 0, 1, 2, i64::MAX - 1, i64::MAX];
    for op in [Add, Sub, Mul, Less, Greater, Eq] {
        for x in values {
            for y in values {
                let run = |a, b| unpack(source::binary(op, a, b).ok().unwrap());
                let expected = run(num(x), num(y));
                assert_eq!(run(V::Small(x), V::Small(y)), expected);
                assert_eq!(run(V::Small(x), num(y)), expected);
                assert_eq!(run(num(x), V::Small(y)), expected);
            }
        }
    }
}
