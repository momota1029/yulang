//! Keep both source translations available to check the proof boundary.
use super::lower::Analysis;
use super::{Code, Mode, Stats, source};
use yu_core::effect::nominal::syntax::Prelude;

fn compare(text: &str, expected: &[u8], removed: usize) -> (Stats, Stats) {
    let lib = Prelude::standard().unwrap();
    let (script, input) = lib.compile_cps_input(text.into()).unwrap();
    assert_eq!(source::original(&script).unwrap(), expected);
    let mut last = None;
    for selective in [true, false] {
        let guarded = Code::with_analysis(&input, selective, Analysis::Guarded);
        let planned = Code::with_analysis(&input, selective, Analysis::Boundaries);
        let current = Code::from_input(&input, selective);
        for mode in Mode::ALL {
            let run = |code: &Code<'_>| {
                let mut stats = Stats::default();
                let bytes = source::execute(code, &input, mode, &mut stats).unwrap();
                assert_eq!(bytes, expected);
                stats
            };
            let old = run(&guarded);
            let current = run(&current);
            assert_eq!(old.chosen, current.chosen);
            assert_eq!(old.resumes, current.resumes);
            let new = run(&planned);
            assert_eq!(old.chosen, new.chosen);
            assert_eq!(old.resumes, new.resumes);
            assert_eq!(new.elided, removed, "{text}\n{new:?}");
            assert_eq!(old.activations, new.activations + removed);
            last = Some((old, new));
        }
    }
    last.unwrap()
}

#[test]
fn an_escaped_shallow_suffix_needs_no_former_owner() {
    let (old, new) = compare(include_str!("examples/escape.yu"), b"701\n802\n", 1);
    assert_eq!((old.crossings, new.crossings), (2, 0));
}

#[test]
fn intervening_handlers_and_higher_order_results_stay_protected() {
    compare(include_str!("examples/protected.yu"), b"501\n", 0);
    compare(include_str!("examples/reentry.yu"), b"10050\n", 0);
    let (_, new) = compare(include_str!("examples/forward.yu"), b"501\n", 1);
    assert_eq!(new.activations, 1);
}

#[test]
fn unrelated_sibling_operation_and_alias() {
    compare(include_str!("examples/disjoint.yu"), b"20\n", 1);
}

#[test]
fn repeated_calls_share_one_static_decision() {
    let (old, new) = compare(include_str!("examples/repeated.yu"), b"36\n", 1);
    assert_eq!((old.crossings, new.crossings), (8, 0));
}

#[test]
fn one_sending_branch_is_not_a_must_send() {
    compare(
        r"act ask:
    our get: () -> int
our run h = catch ((if false: ask::get() else: 4) + h 0):
    ask::get(), k -> 91
say (catch (run (\x -> ask::get() * 10)): ask::get(), j -> j 5)",
        b"54\n",
        0,
    );
}

#[test]
fn all_branches_send_before_the_callback() {
    let src = include_str!("examples/escape.yu").replace(
        "ask::get() + h 0",
        "(if true: ask::get() else: ask::get()) + h 0",
    );
    compare(&src, b"701\n802\n", 1);
}

#[test]
fn union_of_possible_callback_effects_preserves_conflicts() {
    compare(
        r"act ask:
    our get: () -> int
our fire h = catch (h 0 + ask::get()):
    ask::get(), k -> k 1
my cb = if false: (\x -> x * 100) else: (\x -> ask::get() * 100)
say (catch (fire cb): ask::get(), j -> j 5)",
        b"501\n",
        0,
    );
}

#[test]
fn nested_handler_may_consume_the_first_send() {
    compare(
        r"act ask:
    our get: () -> int
our f h = catch ((catch (ask::get()): ask::get(), k -> 4) + h 0):
    ask::get(), k -> k 11
say (catch (f (\x -> ask::get() * 10)): ask::get(), j -> j 5)",
        b"54\n",
        0,
    );
}

#[test]
fn boundary_analysis_alone_cannot_follow_a_forwarded_formal() {
    compare(
        r"act ask:
    our get: () -> int
our eval f = f 1
our forward h = eval h
say (catch (forward (\x -> ask::get() + x)): ask::get(), j -> j 5)",
        b"6\n",
        0,
    );
}

#[test]
fn a_closure_capturing_the_formal_stays_dynamic() {
    compare(
        r"act ask:
    our get: () -> int
our returner h = \x -> h x
my cb = returner (\x -> ask::get() + x)
say (catch (cb 3): ask::get(), k -> k 9)",
        b"12\n",
        0,
    );
}

// Unrelated keys do not disable the pass. A shared expression can have
// several scopes and must be left alone.
#[test]
fn wide_directories_work_but_ambiguous_scopes_stay_dynamic() {
    use super::{
        Op, Term, Word,
        lower::{Action, Finish},
    };
    use yu_core::effect::nominal::syntax::script::cps::Input;
    let trial = |count: usize, shared: bool| {
        use Op::*;
        let mut ops = vec![
            Var(0),
            Lit(Word::Unit),
            App(0, 1),
            Lam(2),
            Lit(Word::Unit),
            Lam(4),
            App(3, 5),
        ];
        let mut root = 6;
        if shared {
            ops.push(Pair(root, root));
            root += 1;
        }
        for i in 0..count {
            ops.extend([
                Lit(Word::Unit),
                Request((0, i as u64), root + 1),
                Pair(root, root + 2),
            ]);
            root += 3;
        }
        let input = Input {
            graph: Term::new(ops).unwrap(),
            binaries: vec![],
            outputs: 0,
        };
        let previous = Code::with_analysis(&input, true, Analysis::Boundaries);
        let old = previous
            .joins
            .iter()
            .any(|join| matches!(join.action, Action::Left(Finish::Unprotected, _)));
        let code = Code::from_input(&input, true);
        let new = matches!(code.blocks[6].entry, super::lower::Entry::Direct);
        assert_eq!(old, new);
        new
    };
    assert!(trial(64, false));
    assert!(trial(65, false));
    assert!(!trial(0, true));
}

// Operation 63 is sent before the formal. Operation 64 owns the catch
// and is also sent by the callback. Merging their must bits would let
// the callback reach the wrong handler.
#[test]
fn a_colliding_may_bit_cannot_certify_a_shallow_exit() {
    use super::{
        Op, Term, Word,
        lower::{Action, Finish},
    };
    use Op::*;
    use yu_core::effect::nominal::syntax::script::cps::{Input, Primitive};
    let mut ops = Vec::new();
    for i in 0..63 {
        let x = ops.len();
        ops.extend([Lit(Word::Unit), Request((0, i), x)]);
    }
    let n = ops.len();
    ops.extend([
        Lit(Word::Unit),
        Request((0, 63), n),
        Var(0),
        Lit(Word::Unit),
        App(n + 2, n + 3),
        Pair(n + 1, n + 4),
        Var(0),
        Lit(Word::Unit),
        Handler((0, 64), n + 5, n + 6, n + 7),
        Lam(n + 8),
        Lit(Word::Unit),
        Request((0, 64), n + 10),
        Lam(n + 11),
        App(n + 9, n + 12),
    ]);
    let mut body = ops.len() - 1;
    for i in (0..63).rev() {
        ops.push(Pair(2 * i + 1, body));
        body += 1;
    }
    let input = Input {
        graph: Term::new(ops).unwrap(),
        binaries: vec![(n + 5, Primitive::Add)],
        outputs: 0,
    };
    let code = Code::from_input(&input, true);
    assert_eq!(code.keys.len(), 65);
    assert!(
        !code
            .joins
            .iter()
            .any(|j| matches!(j.action, Action::Left(Finish::Unprotected, _)))
    );
}
