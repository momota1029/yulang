//! PAM, fixed assignments and CLARA share the Dissimilarity interface.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::stats::distance::*
use std::stats::medoids::*
my x = [[0.0],[1.0],[2.0],[7.0],[8.0],[9.0]]
my cloud = with_metric manhattan x
"#;

#[test]
fn build_and_swap_choose_actual_rows_from_either_initialization() {
    let code = r#"my a = pam 2 x
my b = pam_distances_from [0,1] cloud
(a.initial,a.medoids,a.sizes,a.swaps)
(a.labels,a.distances)
(b.initial,b.medoids,b.sizes,b.swaps)
a.medoid_values ["a","b","c","d","e","f"]
medoid_values x b
my fixed = assign_medoids [4,1] cloud
(fixed.medoids,fixed.labels,fixed.swaps)"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "([3, 1], [1, 4], [3, 3], 1)",
            "([0, 0, 0, 1, 1, 1], [1.0, 0.0, 1.0, 1.0, 0.0, 1.0])",
            "([0, 1], [1, 4], [3, 3], 1)",
            r#"["b", "e"]"#,
            "[[1.0], [8.0]]",
            "([1, 4], [0, 0, 0, 1, 1, 1], 0)",
        ]
    );
    close(
        &format!("{USE}my fit = pam 2 x\nfit.history[0]\nfit.history[1]\nfit.objective"),
        &[5.0 / 6.0, 4.0 / 6.0, 4.0 / 6.0],
    );
}

#[test]
fn ties_keep_distinct_owners_and_a_single_medoid_can_move() {
    let code = r#"my z = [[0.0],[0.0],[0.0],[0.0]]
my both = pam 2 z
(both.medoids,both.labels,both.sizes,both.objective)
my all = pam 4 z
(all.medoids,all.labels,all.sizes)
my a = pam_from [0] [[0.0],[3.0],[7.0]]
(a.medoids,a.labels,a.swaps)
my singleton = pam 1 [[4.0]]
(singleton.medoids,singleton.objective)
my d = distance_space {size:3,metric:\i j -> 1.0*(j-i)}
my f = assign_medoids [2,0] d
(f.medoids,f.labels)"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "([2, 3], [0, 0, 0, 1], [3, 1], 0.0)",
            "([0, 1, 2, 3], [0, 1, 2, 3], [1, 1, 1, 1])",
            "([1], [0, 0, 0], 1)",
            "([0], 0.0)",
            "([0, 2], [0, 0, 1])",
        ]
    );
}

#[test]
fn candidate_costs_do_not_require_a_representable_raw_sum_or_square() {
    let code = r#"my d = precomputed [[0.0,1.0e308,1.0e308],[1.0e308,0.0,1.0e308],[1.0e308,1.0e308,0.0]]
(pam_distances 1 d).objective/1.0e308
my tiny = [[0.0],[1.0e-200],[2.0e-200],[9.0e-200],[10.0e-200],[11.0e-200]]
(pam 2 tiny).objective/1.0e-200"#;
    close(&format!("{USE}{code}"), &[2.0 / 3.0, 2.0 / 3.0]);
}

#[test]
fn pam_caches_the_upper_triangle_and_clara_scores_only_selected_columns() {
    let code = r#"my $reads = 0
my measured a b =
    if not (a[0] < b[0]): builtin::abort "noncanonical distance query"
    &reads += 1
    b[0]-a[0]
my space = with_metric measured ((0..<20).map: \i -> [1.0*i])
my part = pam_distances 2 space
$reads
my assigned = assign_medoids [14,4] space
$reads
my trial = clara_distances 912 3 5 2 space
$reads
(part.objective,assigned.objective,trial.fit.objective)"#;
    // 20*19/2 pairs, 2*19 assignments, 3*(5*4/2 + 2*19) for CLARA.
    assert_eq!(
        roots(&format!("{USE}{code}")),
        ["190", "228", "372", "(2.5, 2.5, 2.5)"]
    );
}

#[test]
fn clara_selects_by_full_cost_and_translates_the_local_medoid_indices() {
    let code = r#"my trials = clara_samples 2 [[0,2,3,5],[1,2,4,5],[0,1,3,4]] x
(trials.selected,trials.sample,trials.fit.medoids)
trials.local_fit.medoid_values trials.sample
my a = clara_distances 17 6 4 2 cloud
(a.seed,a.selected,a.sample,a.fit.medoids,a.fit.labels)
my full = clara 17 3 6 2 x
(full.seed,full.selected,full.fit.medoids,builtin::length full.scores)
my k = clara 17 3 2 2 x
(builtin::length k.sample,k.scores[0] == k.scores[2])"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "(1, [1, 2, 4, 5], [2, 4])",
            "[2, 4]",
            "(1262131714, 5, [0, 1, 2, 3], [1, 3], [0, 0, 0, 1, 1, 1])",
            "(17, 0, [1, 4], 3)",
            "(2, true)",
        ]
    );
}

#[test]
fn custom_distances_and_unsorted_samples_keep_local_and_full_row_orders_separate() {
    let code = r#"use std::stats::methods::*
struct stations {km:list float} with:
    impl Dissimilarity:
        pub s.point_count = builtin::length s.km
        pub s.distance_of pair = s.km[pair[1]]-s.km[pair[0]]
my stops = stations {km:[0,1,2,7,8,9]}
my t = stops.clara_distance_samples 2 [[5,4,3,2,1,0],[2,4]]
(t.selected,t.sample,t.local_fit.medoids)
t.local_fit.medoid_values t.sample
(t.fit.medoids,t.fit.labels)
t.fit.medoid_values [just 10,nil,just 12,just 13,just 14,nil]
(stops.pam_distances 2).medoids"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "(0, [5, 4, 3, 2, 1, 0], [1, 4])",
            "[4, 1]",
            "([1, 4], [0, 0, 0, 1, 1, 1])",
            "[opt::nil, opt::just 14]",
            "[1, 4]",
        ]
    );
}

#[test]
fn invalid_initialization_samples_and_dissimilarities_are_rejected() {
    for (call, reason) in [
        ("pam 0 x", "invalid medoid count"),
        ("pam 7 x", "invalid medoid count"),
        ("pam_from [] x", "invalid medoid count"),
        ("pam_from [1,1] x", "repeated medoid index"),
        ("assign_medoids [-1,3] cloud", "invalid medoid index"),
        ("clara 0 4 3 2 x", "seed outside"),
        ("clara 12 0 3 2 x", "at least one medoid sample"),
        ("clara 12 4 7 2 x", "invalid medoid sample size"),
        ("clara 12 4 2 3 x", "invalid medoid sample size"),
        ("clara_samples 2 [] x", "at least one medoid sample"),
        ("clara_samples 2 [[0,2],[0,6]] x", "invalid medoid index"),
        ("clara_samples 2 [[0,1,1]] x", "repeated medoid index"),
        ("(pam 2 x).medoid_values [0]", "unequal column lengths"),
        (
            "pam_distances 2 (with_metric (\\a b -> -1.0) x)",
            "nonnegative distance",
        ),
        (
            "pam_distances 2 (with_metric (\\a b -> 0.0/0.0) x)",
            "nonnegative distance",
        ),
    ] {
        let result = execute(&format!("{USE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
