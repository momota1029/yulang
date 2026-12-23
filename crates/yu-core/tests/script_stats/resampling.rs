use super::{RunError, close, execute, roots};

#[test]
fn bootstrap_fit_exposes_replicates_through_observations() {
    close(
        r#"use std::stats::*
use std::stats::methods::*
my x = [0,2,7,10,12,14,21,24]
my b = x.bootstrap_fit 14 40 mean
b.observation 2
b.stream_summary.mean
b.summary.estimate
b.summary.stderr
b.adjustment.acceleration
b.adjustment.z0
(b.bca 0.95).lower
(b.bca 0.95).upper"#,
        &[
            15.0,
            11.221875,
            11.25,
            3.233375565578011,
            0.010915513282228388,
            0.22111871299757027,
            6.5,
            18.041849402664618,
        ],
    );
}

#[test]
fn paired_indices_travel_together_and_constant_statistics_still_have_percentiles() {
    let source = r#"use std::stats::*
use std::stats::resampling::*
my delta (a: list float) (b: list float) =
    mean: (0..<builtin::length a).fold [] (\v i -> v+[a[i]-b[i]])
my b = bootstrap_pairs_fit 17 4 delta [2,4,6,8] [1,3,5,7]
b.values
b.jack
b.stderr
(b.percentile 0.9).lower
(b.basic 0.9).upper
(b.normal_interval 0.9).lower"#;
    assert_eq!(
        roots(source),
        [
            "[1.0, 1.0, 1.0, 1.0]",
            "[1.0, 1.0, 1.0, 1.0]",
            "0.0",
            "1.0",
            "1.0",
            "1.0"
        ]
    );
}

#[test]
fn design_specific_samples_keep_strata_block_order_and_seed() {
    let source = r#"use std::stats::*
use std::stats::resampling::*
my x = [1,2,3,4,5]
my g = ["a","b","c","b","a"]
my first = circular_bootstrap 99 2 3 mean x
my rest = circular_bootstrap first.seed 3 3 mean x
my all = circular_bootstrap 99 5 3 mean x
first.values+rest.values
all.values
rest.seed
all.seed
(block_indices 99 5 5 false).values
(weighted_resample 18 4 [0,0,1,0,0] g).values
my third (xs:list float) = xs[2]
(stratified_bootstrap 4 4 g third x).values"#;
    let r = roots(source);
    assert_eq!(r[0], r[1]);
    assert_eq!(r[2], r[3]);
    assert_eq!(
        &r[4..],
        [
            "[0, 1, 2, 3, 4]",
            r#"["c", "c", "c", "c"]"#,
            "[3.0, 3.0, 3.0, 3.0]"
        ]
    );
}

#[test]
fn exact_group_allocations_and_paired_swaps_distinguish_two_sided_conventions() {
    close(
        r#"use std::stats::*
use std::stats::resampling::*
my delta a b = mean a - mean b
my groups = exact_permutation 10 delta [1,2,3] [5,8]
my swaps = exact_swaps 8 delta [1,2,3] [5,8,6]
groups.p_value
groups.p_less
groups.p_greater
groups.p_doubled
swaps.p_value
swaps.p_doubled
(exact_swaps 4 delta [1,1] [1,1]).p_value"#,
        &[0.1, 0.1, 1.0, 0.2, 0.25, 0.25, 1.0],
    );
}

#[test]
fn invalid_designs_and_undefined_corrections_are_explicit() {
    for (call, reason) in [
        ("sample_indices 0 0 3", "seed outside"),
        ("sample_indices 42 (-1) 5", "negative draw"),
        ("sample_indices 42 6 5", "larger than population"),
        ("exact_swaps 7 delta [1,2,3] [5,8,6]", "exceeds limit"),
        ("exact_permutation 9 delta [1,2,3] [5,8]", "exceeds limit"),
        ("block_indices 99 6 5 false", "block length"),
        ("weighted_resample 19 2 [0,0] [1,2]", "positive"),
        ("stratified_bootstrap 99 3 [\"a\"] mean [1,2]", "unequal"),
        ("bootstrap_fit 19 1 mean [1,2]", "two replicates"),
        (
            "(bootstrap_fit 19 3 mean [1,1,1]).bca 0.95",
            "jackknife acceleration",
        ),
        ("bca_adjustment 0 [2,4,6] [1,2]", "outside replicates"),
        ("studentized_interval 0.9 3 2 [1,2] [0,1]", "positive"),
    ] {
        let source = format!(
            "use std::stats::*\nuse std::stats::resampling::*\nuse std::stats::sample::*\nmy delta a b = mean a - mean b\n{call}"
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn partial_and_wrapped_blocks_and_ordered_complements_keep_their_positions() {
    let source = r#"use std::stats::sample::*
use std::stats::resampling::*
my a = block_indices 5 3 7 false
my b = block_indices 5 7 7 true
a.values
a.seed
b.values
b.seed
my ordered xs = (1..<builtin::length xs).fold true: \ok i -> ok and xs[i-1] < xs[i]
my delta x y =
    if not (ordered x and ordered y): builtin::abort "unordered allocation"
    x[0]-y[0]
(exact_permutation 35 delta [1,2,3] [4,5,6,7]).allocations
(exact_permutation 35 delta [1,2,3,4] [5,6,7]).allocations
my empty = bootstrap_pairs 5 0 delta [1] [2]
(empty.seed,empty.values)
(resample 5 0 []).values"#;
    assert_eq!(
        roots(source),
        [
            "[4, 5, 6, 4, 5, 6, 3]",
            "1670799424",
            "[6, 0, 1, 2, 3, 4, 5]",
            "84035",
            "35",
            "35",
            "(5, [])",
            "[]",
        ]
    );
}

#[test]
fn partial_shuffle_follows_replaced_tails_and_colliding_keys_in_draw_order() {
    // The fourth and sixth draws at seed 143 read positions already used.
    // At seed 33, positions 5 and 28, then 1 and 24, share a slot.
    let source = r#"use std::stats::sample::*
my sample_at seed n size =
    my v = sample_indices seed n size
    (v.seed,v.values)
sample_at 42 0 0
sample_at 42 0 1000000
sample_at 42 11 46
sample_at 42 11 47
sample_at 143 6 27
sample_at 33 11 47
(sample 143 6 ((0..<27).map: \i -> i+0.5)).values"#;
    assert_eq!(
        roots(source),
        [
            "(42, [])",
            "(42, [])",
            "(229968128, [23, 27, 12, 18, 19, 10, 0, 1, 13, 33, 41])",
            "(229968128, [0, 14, 43, 34, 42, 32, 20, 39, 7, 12, 29])",
            "(668218839, [22, 14, 12, 26, 1, 24])",
            "(1407822756, [30, 40, 5, 28, 1, 22, 41, 19, 45, 20, 24])",
            "[22.5, 14.5, 12.5, 26.5, 1.5, 24.5]",
        ]
    );
}
