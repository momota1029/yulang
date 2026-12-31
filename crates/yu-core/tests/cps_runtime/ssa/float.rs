//! Resolved conversions inside loops, including guarded continuations.
use super::*;

#[test]
fn typed_callbacks_mixed_operands_and_guarded_inputs() {
    // Closed scalar folds may finish in the earlier numeric evaluator.
    trial(
        r"my plus (s: float) (x: float) = s+x
say: (0..<131).fold 0.5 plus",
        "8515.5\n",
    );
    // A partially applied callback goes through the general SSA path.
    for src in [
        r"my plus a (s: float) (x: float) = s+x+a
say: (0..<131).fold 0.5 (plus 0.0)",
        r"my run f i n s = if i < n: run f (i+1) n (s+f i) else: s
my real (x: float) = x
say: run real 0 131 0.5",
        r"my walk xs i n =
    if i < n: xs[i] + walk xs (i+1) n
    else: 0.5
my xs=(0..<131).map \i -> i
say: walk xs 0 131",
        r"my xs = (0..<131).map \i -> i
my run xs n =
    my $s: float = 0.5
    for i in 0..<n: &s = $s + xs[i]
    $s
say: run xs 131",
    ] {
        let r = trial(src, "8515.5\n");
        assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0), "{src}");
    }
}

#[test]
fn subtracting_a_real_from_an_integer_preserves_operand_order() {
    let r = trial(
        r"my sub (a:float) s x = x-s+a
say: (0..<131).fold 0.5 (sub 0.0)",
        "64.5\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0));
}

#[test]
fn a_resumed_integer_becomes_a_float_at_the_parameter() {
    let r = trial(
        r"act out:
    our give: int -> int
my add s (x: float) = s+x
my numbers n = (0..<n).fold 0.5 \s i -> add s (out::give i)
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> total(k s, s+1)
    ans -> ans+s
say: total(numbers 131, 0)",
        "8646.5\n",
    );
    assert_eq!(
        (r.ssa_steps, r.ssa_requests, r.ssa_rollbacks),
        (131, 131, 0)
    );
}

fn compare_after_reply(offset: i64, n: usize, cut: usize) -> String {
    format!(
        r"act out:
    our give: int -> int
my run off n =
    my $sum = 0
    for i in 0..<n:
        my v = out::give i
        if v+off > 0.5: &sum += 1
    $sum
my total(x:[out] _, s:int) = catch x:
    out::give v, k -> if v == {cut}: s else: total(k v, s+1)
    ans -> ans+s
say: total(run {offset} {n}, 0)"
    )
}

#[test]
fn a_cut_skips_the_guard_and_a_late_miss_discards_prior_replies() {
    let start = (1_i64 << 53) - 3000;
    let early = trial(&compare_after_reply(start, 32768, 3001), "3001\n");
    assert_eq!((early.ssa_requests, early.ssa_rollbacks), (3002, 0));
    let late = trial(&compare_after_reply(start, 32768, 3002), "3002\n");
    assert_eq!((late.ssa_requests, late.ssa_rollbacks), (0, 1));
    let complete = trial(&compare_after_reply(start, 3001, 3010), "6002\n");
    assert_eq!((complete.ssa_requests, complete.ssa_rollbacks), (3001, 0));
}

#[test]
fn an_inferred_floor_makes_division_real_and_leaves_the_global_integer_alone() {
    let r = trial(
        r"my x = if 3 > 1: 1 else: 2.0
my run n =
    my $hits = 0
    for i in 0..<n:
        if x / 0 > i: &hits += 1
    $hits
say: run 131
say: x",
        "131\n1\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (131, 0));
}

#[test]
fn the_same_floor_survives_a_request_for_the_divisor() {
    let r = trial(
        r"my x = if 3 > 1: 1 else: 2.0
act out:
    our give: int -> int
my sum n = (0..<n).fold 0.5 \s i -> s + x / out::give i
my total(body:[out] _, a:int) = catch body:
    out::give v, k -> total(k 2, a+1)
    ans -> ans+a
say: total(sum 131, 0)",
        "197.0\n",
    );
    assert_eq!(
        (r.ssa_steps, r.ssa_requests, r.ssa_rollbacks),
        (131, 131, 0)
    );
}
