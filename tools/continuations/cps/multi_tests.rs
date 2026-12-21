//! A fresh caller can replace the consumed handler but must not
//! replace or lose the handlers captured above it.
use super::{Code, Mode, Stats, lower::Analysis, source};
use yu_core::effect::nominal::syntax::Prelude;

fn compare(text: &str, expected: &[u8]) -> (Stats, Stats) {
    let (script, input) = Prelude::standard()
        .unwrap()
        .compile_cps_input(text.into())
        .unwrap();
    assert_eq!(source::original(&script).unwrap(), expected);
    let full = Code::with_analysis(&input, false, Analysis::Guarded);
    let single = Code::with_analysis(&input, true, Analysis::Effectful);
    let multi = Code::from_input(&input, true);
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
        let reference = run(&full);
        let before = run(&single);
        let after = run(&multi);
        for observed in [&before, &after] {
            assert_eq!(reference.chosen, observed.chosen, "{mode:?}");
            assert_eq!(
                (reference.captures, reference.resumes),
                (observed.captures, observed.resumes)
            );
        }
        last = Some((before, after));
    }
    last.unwrap()
}

#[test]
fn the_inner_handler_is_still_reachable_at_the_same_distance() {
    let (before, after) = compare(include_str!("examples/multi.yu"), b"112212\n");
    assert_eq!((before.effectful, after.effectful), (0, 1));
    assert_eq!((after.effect_sends, after.jumps, after.probes), (3, 3, 0));
    assert_eq!(after.chosen[1], after.chosen[2]);
}

#[test]
fn each_cut_shortens_the_prefix_before_the_next_send() {
    let (_, after) = compare(include_str!("examples/alternating.yu"), b"148\n254\n");
    assert_eq!((after.effect_sends, after.jumps), (5, 3));
    assert_eq!(after.chosen[1], after.chosen[3]);
    assert_ne!(after.chosen[2].2, after.chosen[4].2);
}

#[test]
fn recapture_shares_the_unconsumed_registers() {
    let (before, after) = compare(include_str!("examples/rebind.yu"), b"22\n44\n");
    assert_eq!(after.shared_tails, 2);
    assert!(after.register_reads > after.register_writes);
    assert!(after.copied < before.copied);
}

#[test]
fn sibling_operations_retain_their_own_payloads() {
    let (before, after) = compare(include_str!("examples/multi-fold.yu"), b"8182\n");
    assert_eq!((after.captures, after.resumes), (3, 4));
    assert_eq!((after.effect_sends, after.jumps), (3, 3));
    assert!(before.joins > after.joins);
    assert!(after.register_reads > after.register_writes);
}

#[test]
fn a_nested_payload_can_recapture_an_existing_suffix_alone() {
    let text = r"act a:
    our put: int -> int
act b:
    our put: int -> int
our run f = f 3
my read n = a::put(b::put(n)) + n + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8
say (catch (catch (run read): a::put(x), j -> j (x * 10)):
    b::put(y), k -> k (y + 1) * 100 + k (y + 2))";
    let (_, after) = compare(text, b"7989\n");
    assert_eq!(
        (after.effect_sends, after.jumps, after.shared_tails),
        (3, 3, 2)
    );
}

#[test]
fn every_nesting_of_three_handlers_preserves_the_installations() {
    for order in ["abc", "acb", "bac", "bca", "cab", "cba"] {
        let mut expr = "(run read)".to_string();
        for op in order.chars() {
            let n = op as u32 - 'a' as u32 + 1;
            expr = format!("(catch {expr}: {op}::get(), k -> k {n})");
        }
        let text = format!(
            "act a:
    our get: () -> int
act b:
    our get: () -> int
act c:
    our get: () -> int
our run f = f 4
my read n = a::get() * 1000 + b::get() * 100 + c::get() * 10 + n
say {expr}"
        );
        let (_, after) = compare(&text, b"1234\n");
        let mut live = order.len();
        let mut jumps = 0;
        for key in ['a', 'b', 'c'] {
            let pos = order.find(key).unwrap();
            if pos < live {
                live = pos;
                jumps += 1;
            }
        }
        assert_eq!((after.effect_sends, after.jumps), (3, jumps), "{order}");
    }
}

#[test]
fn a_resumed_choice_changes_which_operation_runs_first() {
    let text = r"act pick:
    our flag: () -> bool
act a:
    our get: () -> int
act b:
    our get: () -> int
our run f = f 1
my ab n = a::get() * 10 + b::get() + n
my ba n = b::get() * 10 + a::get() + n
say (catch (catch (catch (catch (catch (run (if pick::flag(): ab else: ba)):
    b::get(), j -> j 4): a::get(), j -> j 2):
    pick::flag(), k -> k true * 100 + k false):
    a::get(), unused -> 0): b::get(), unused -> 0)";
    let (_, after) = compare(text, b"2543\n");
    assert_eq!((after.effectful, after.effect_sends), (2, 4));
    assert_eq!(after.jumps, 4);
    assert_eq!(after.chosen[1], after.chosen[4]);
    assert_eq!(after.chosen[2], after.chosen[3]);
}

#[test]
fn a_shallow_cut_cannot_jump_past_a_replacement_for_the_same_operation() {
    let text = r"act a:
    our get: () -> int
act b:
    our get: () -> int
our run f = f 1
my read n = a::get() * 100 + b::get() * 10 + a::get() + n
say (catch (catch (catch (run read): b::get(), j -> j 3):
    a::get(), k -> catch (k 2): a::get(), z -> z 5):
    a::get(), unused -> 0)";
    let (_, after) = compare(text, b"236\n");
    assert_eq!((after.effect_sends, after.jumps), (3, 2));
    assert_ne!(after.chosen[0].2, after.chosen[2].2);
}
