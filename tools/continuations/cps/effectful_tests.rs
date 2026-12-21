//! Compare the selected entry with both the ordinary guarded call and
//! the previous scalar-only pass, including the exact handler installation.
use super::{Code, Mode, Stats, lower::Analysis, source};
use yu_core::effect::nominal::syntax::Prelude;

fn check(
    text: &str,
    expected: &[u8],
    hits: (usize, usize),
    counts: (usize, usize),
) -> (Stats, Stats) {
    check_passes(text, expected, hits, hits, counts)
}

fn check_passes(
    text: &str,
    expected: &[u8],
    hits: (usize, usize),
    new_hits: (usize, usize),
    counts: (usize, usize),
) -> (Stats, Stats) {
    let (script, input) = Prelude::standard()
        .unwrap()
        .compile_cps_input(text.into())
        .unwrap();
    assert_eq!(source::original(&script).unwrap(), expected);
    let guarded = Code::with_analysis(&input, false, Analysis::Guarded);
    let previous = Code::with_analysis(&input, true, Analysis::Selected);
    let next = Code::with_analysis(&input, true, Analysis::Effectful);
    let multi = Code::from_input(&input, true);
    let mut last = None;
    for mode in Mode::ALL {
        let run = |code: &Code<'_>| {
            let mut stats = Stats::default();
            assert_eq!(
                source::execute(code, &input, mode, &mut stats).unwrap(),
                expected
            );
            assert_eq!((stats.captures, stats.resumes), counts);
            stats
        };
        let reference = run(&guarded);
        let before = run(&previous);
        let after = run(&next);
        let integrated = run(&multi);
        assert_eq!(reference.chosen, integrated.chosen);
        assert_eq!(reference.chosen, before.chosen);
        assert_eq!(reference.chosen, after.chosen);
        assert_eq!((before.effectful, before.effect_sends), (0, 0));
        assert_eq!((after.effectful, after.effect_sends), hits, "{mode:?}");
        assert_eq!(
            (integrated.effectful, integrated.effect_sends),
            new_hits,
            "{mode:?}"
        );
        last = Some((before, integrated));
    }
    last.unwrap()
}

#[test]
fn both_rows_survive_a_suspending_choice() {
    let (before, after) = check(
        include_str!("examples/partial.yu"),
        b"614\n",
        (1, 1),
        (2, 3),
    );
    assert_eq!((before.selected, after.selected), (1, 1));
    assert!(after.jumps > before.jumps);
    assert!(after.probes < before.probes);
}

#[test]
fn forwarding_retains_the_answer_and_avoids_the_inner_guard() {
    let (before, after) = check(
        include_str!("examples/mixed.yu"),
        b"14\n116\n",
        (1, 1),
        (1, 2),
    );
    assert_eq!((before.activations, after.activations), (1, 0));
    assert_eq!((after.jumps, after.probes), (1, 0));
}

#[test]
fn a_shallow_capture_rebinds_the_second_send_on_every_invocation() {
    let (_, after) = check(
        include_str!("examples/rebind.yu"),
        b"22\n44\n",
        (1, 3),
        (3, 4),
    );
    assert_eq!(after.jumps, 1);
    assert_ne!(after.chosen[1].2, after.chosen[2].2);
}

#[test]
fn one_of_eight_invocations_sends_and_the_suffix_runs_twice() {
    let (before, after) = check(
        include_str!("examples/conditional-send.yu"),
        b"5354\n",
        (1, 1),
        (1, 2),
    );
    assert!(after.joins < before.joins);
    assert_eq!((after.jumps, after.probes), (1, 0));
}

#[test]
fn nested_payload_resumes_before_the_outer_request() {
    let text = r"act ask:
    our get: int -> int
our run f = f 1 * 2
my read n = ask::get(ask::get(n) + 1) + 3
say (catch (catch (run read): ask::get(x), k -> k (x + 2)):
    ask::get(y), j -> j (y * 10))";
    let (_, after) = check(text, b"86\n", (1, 2), (2, 2));
    assert_eq!(after.jumps, 1);
}

#[test]
fn a_suspended_test_selects_a_branch_before_calling_a_helper() {
    let text = r"act ask:
    our get: int -> int
my inc n = n + 1
our run f = inc (f 3)
my read n = if ask::get(n) > 1: n + 1 else: n * 10
say (catch (run read): ask::get(x), k -> k 0 * 100 + k 2)";
    check(text, b"3105\n", (1, 1), (1, 2));
}

#[test]
fn a_dynamic_choice_can_pick_two_different_operations() {
    let text = r"act a:
    our read: () -> int
act b:
    our read: () -> int
our run f = f 4
my left n = n + a::read()
my right n = n + b::read()
my choice = if true: left else: right
say (catch (catch (run choice): a::read(), k -> k 1): b::read(), k -> k 7)";
    for (s, out) in [
        (text.to_owned(), &b"5\n"[..]),
        (text.replace("if true", "if false"), b"11\n"),
    ] {
        let (_, after) = check(&s, out, (1, 1), (1, 1));
        assert_eq!(after.jumps, 1);
    }
}

#[test]
fn conflicting_handlers_stay_dynamic_but_distinct_operations_can_specialize() {
    // The inner handler cannot see the callback. Its two resumptions
    // and exact trace are checked against the other passes in source_tests.
    let (_, input) = Prelude::standard()
        .unwrap()
        .compile_cps_input(include_str!("examples/protected.yu").into())
        .unwrap();
    let code = Code::from_input(&input, true);
    for mode in Mode::ALL {
        let mut stats = Stats::default();
        assert_eq!(
            source::execute(&code, &input, mode, &mut stats).unwrap(),
            b"501\n"
        );
        assert_eq!(
            (stats.effectful, stats.effect_sends, stats.activations),
            (0, 0, 1)
        );
    }
    let text = r"act a:
    our read: () -> int
act b:
    our read: () -> int
our run f = f 4
my both n = a::read() + n + b::read()
say (catch (catch (run both): a::read(), k -> k 1): b::read(), k -> k 7)";
    check_passes(text, b"12\n", (0, 0), (1, 2), (2, 2));
}

#[test]
fn an_unused_branch_never_dispatches() {
    let text = include_str!("examples/conditional-send.yu").replace("n == 3", "n == 9");
    let (_, after) = check(&text, b"54\n", (1, 0), (0, 0));
    assert_eq!((after.jumps, after.probes), (0, 0));
}

#[test]
fn unhandled_sends_retain_the_suffix_and_overflow_is_not_an_exact_key() {
    use super::{Op::*, Stop, Term, V, Word, evidence::Context, fixtures::num};
    use yu_core::effect::nominal::syntax::script::cps::{Input, Primitive};
    // (λf. f () + 3) (λ_. request ()) after N unused operation definitions.
    for count in [0, 62, 63, 64] {
        let mut ops = Vec::new();
        for i in 0..count {
            let j = ops.len();
            ops.extend([Lit(Word::Unit), Request((0, i), j), Lam(j + 1)]);
        }
        let key = (0, count);
        let i = ops.len();
        ops.extend([
            Var(0),
            Lit(Word::Unit),
            App(i, i + 1),
            num(3),
            Pair(i + 2, i + 3),
            Lam(i + 4),
            Lit(Word::Unit),
            Request(key, i + 6),
            Lam(i + 7),
            App(i + 5, i + 8),
        ]);
        for j in (0..i).step_by(3).rev() {
            ops.push(LetE(j + 2, ops.len() - 1));
        }
        let input = Input {
            graph: Term::new(ops).unwrap(),
            binaries: vec![(i + 4, Primitive::Add)],
            outputs: 0,
        };
        let code = Code::from_input(&input, true);
        for mode in Mode::ALL {
            let mut stats = Stats::default();
            let Err(Stop::Request(actual, V::Leaf(Word::Unit), weights, k)) =
                code.run(mode, &mut stats, 10000)
            else {
                panic!("missing request")
            };
            assert_eq!(actual, key);
            assert!(weights.is_empty());
            assert_eq!(stats.effect_sends, usize::from(count < 63));
            for answer in [5, 7] {
                let mut ctx = Context::new(&code, mode);
                let job = ctx.invoke(&k, V::Small(answer), &mut stats);
                assert!(
                    matches!(code.drive(ctx,&mut stats,500,job),Ok(V::Small(n)) if n==answer+3)
                );
            }
        }
    }
}

#[test]
fn a_wide_left_operand_survives_two_replies() {
    let text = r"act ask:
    our get: () -> int
our run f = f 4294967296
my read n = n * n + ask::get()
say (catch (run read): ask::get(), k -> k 1 + k 2)";
    check(text, b"36893488147419103235\n", (1, 1), (1, 2));
}

#[test]
fn the_operand_may_have_consumed_the_nearest_handler_for_the_same_key() {
    let text = r"act ask:
    our get: () -> int
our run f = f 5
my inc n = n + 1
my read n = n + ask::get()
say (catch (catch (catch (run (if ask::get() > 0: read else: inc)):
    ask::get(), k -> k 1 * 100 + k 0):
    ask::get(), j -> j 7): ask::get(), unused -> 0)";
    let (_, after) = check(text, b"1206\n", (1, 1), (2, 3));
    assert_eq!(after.jumps, 1);
    assert_ne!(after.chosen[0].2, after.chosen[1].2);
}

#[test]
fn reentry_through_a_guard_skips_only_the_plain_frames() {
    let text = r"act ask:
    our get: () -> int
our apply f = f 3 + 7
my read n = ask::get() * 10 + ask::get() + n
my saved = catch (apply read):
    ask::get(), k -> k
    v -> \_ -> v
our fire f = catch (f 1): ask::get(), j -> j 1000
say (catch (fire saved): ask::get(), j -> j 2)";
    let (_, after) = check(text, b"22\n", (1, 2), (2, 2));
    assert_eq!(after.jumps, 1);
    assert!(after.crossings > 0);
}

#[test]
fn shared_instructions_take_evidence_from_each_application() {
    let text = r"act ask:
    our get: () -> int
our run f = f 2
my read n = n + ask::get()
say (catch (run read): ask::get(), k -> k 7)
say (catch (10 + run read): ask::get(), k -> k 9)";
    let (_, after) = check(text, b"9\n21\n", (2, 2), (2, 2));
    assert_eq!((after.jumps, after.probes), (2, 0));
}
