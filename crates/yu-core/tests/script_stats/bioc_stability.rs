//! Draw order and reference cluster order are independent.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::bioc::bluster::*
use std::bioc::delayed::*
use std::bioc::stability::*
use std::stats::*
use std::stats::partitions::*
my classify cut rows = rows.map: \p -> if p[0] < cut: -5 else: 0
"#;

#[test]
fn absent_groups_and_undefined_pairs_do_not_contribute_zeros() {
    let src = r#"my $reads = 0
my read i j =
    &reads += 1
    1.0*i
my x = delayed 4 1 read
my labels = [8,8,-4,-4]
my d = [[2,3,1,0],[3,3,3],[1,0,0],[3,1,2,0]]
my s = x.resampled_stability d labels (classify 2.0)
(s.levels,s.sizes,s.counts,s.ratio)
(s.scores,s.index,$reads)
my u = x.resampled_stability_by unadjusted_pairwise_rand mean d labels (classify 2.0)
(u.counts,u.ratio,$reads)
my missing = x.resampled_stability [[3,3,3]] labels (classify 2.0)
(missing.counts,missing.ratio,missing.index)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([8, -4], [2, 2], [[2, 2], [0, 2]], [[opt::just 1.0, opt::just 1.0], [opt::nil, opt::just 1.0]])",
            "([1.0, 1.0, 1.0, 1.0], 1.0, 4)",
            "([[3, 2], [0, 3]], [[opt::just 1.0, opt::just 1.0], [opt::nil, opt::just 1.0]], 8)",
            "([[0, 0], [0, 0]], [[opt::nil, opt::nil], [opt::nil, opt::nil]], 1.0)",
        ]
    );
}

#[test]
fn reordered_subsets_fill_the_original_upper_triangle() {
    let src = r#"my x = [[0.0],[1.0],[2.0],[3.0],[4.0],[5.0]]
my groups = [7,7,9,9,1,1]
my draws = [[5,4,0,0],[3,2,0,0],[4,5,1,1]]
my s = x.resampled_stability_by unadjusted_pairwise_rand mean draws groups (classify 4.0)
s.counts
s.ratio"#;
    // Group 9 and group 7 are combined by the cut. The pair (9,1)
    // is never seen. The other two pairs are seen in reverse order.
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "[[3, 1, 2], [0, 1, 0], [0, 0, 2]]",
            "[[opt::just 1.0, opt::just 0.0, opt::just 1.0], [opt::nil, opt::just 1.0, opt::nil], [opt::nil, opt::nil, opt::just 1.0]]",
        ]
    );
}

#[test]
fn one_matrix_read_serves_an_ordered_sweep_including_duplicate_settings() {
    let src = r#"my $reads = 0
my read i j =
    &reads += 1
    1.0*i
my m = delayed 4 1 read
my result = m.cluster_sweep [2.0,1.0,2.0] classify
(result.settings,result.counts,result.partitions,$reads)
my base = [6,6,3,3]
my s = base.cluster_stability result.partitions
(s.levels,s.counts,s.index)
my plain = base.cluster_stability_by unadjusted_pairwise_rand mean result.partitions
plain.counts"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([2.0, 1.0, 2.0], [2, 2, 2], [[-5, -5, 0, 0], [-5, 0, 0, 0], [-5, -5, 0, 0]], 4)",
            "([6, 3], [[3, 3], [0, 3]], 1.0)",
            "[[3, 3], [0, 3]]",
        ]
    );
}

#[test]
fn seeded_draws_can_be_replayed_and_continued_in_either_summary() {
    let src = r#"my x = [[0.0],[1.0],[2.0],[5.0],[6.0],[8.0]]
my a = [8,8,8,1,1,1]
my f = classify 2.0
my first = bootstrap_indices 17 6
(first.seed,first.values)
my full = x.bootstrap_stability 17 8 a f
my head = x.bootstrap_agreement 17 3 a f
my tail = x.bootstrap_agreement head.seed 5 a f
my all = x.bootstrap_agreement 17 8 a f
(full.seed,head.seed,tail.seed,all.seed,full.summary.counts)
my agree u v = (0..<8).fold true: \ok i ->
    my d = u[i]-v[i]
    ok and d < 1.0e-12 and d > (-1.0e-12)
(agree full.summary.scores all.values,agree (head.values+tail.values) all.values)
my ordinary = x.bootstrap_agreement_by rand_score 17 8 a f
my plain = x.bootstrap_stability_by unadjusted_pairwise_rand mean 17 8 a f
(ordinary.seed,plain.seed,agree ordinary.values plain.summary.scores)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "(1551140683, [4, 2, 0, 2, 4, 0])",
            "(85944842, 281039393, 85944842, 85944842, [[6, 8], [0, 7]])",
            "(true, true)",
            "(85944842, 85944842, true)",
        ]
    );
}

#[test]
fn refitting_graph_partitions_preserves_draw_order() {
    let src = r#"use std::bioc::graphs::*
use std::bioc::communities::*
my x = [[0.0],[1.0],[2.0],[5.0],[6.0],[8.0]]
my split k pts = (pts.make_knn_graph k).louvain.membership
my runs = x.cluster_sweep [1,2] split
my replay = x.resampled_stability [[3,3,2,3,5,4]] runs.partitions[0] (split 2)
my b = x.bootstrap_stability 17 4 runs.partitions[1] (split 2)
replay.index
b.summary.scores[2]"#;
    close(&format!("{USE}{src}"), &[-4.0 / 23.0, -4.0 / 23.0]);
}

#[test]
fn invalid_draws_seeds_classifiers_and_summaries_abort() {
    let data = r#"my fail i j = builtin::abort "read too early"
my bad = delayed 2 1 fail
my x = [[0.0],[1.0]]
my f = classify 0.5
my a = [0,1]
my ratio = [[just 1.0,just 1.0],[nil,just 1.0]]
my broken u v = {levels:[0,0],ratio:ratio,index:1.0}
"#;
    for (call, reason) in [
        ("bad.cluster_sweep [] classify", "no cluster settings"),
        (
            "bad.resampled_stability [[1],[2]] a f",
            "index out of bounds",
        ),
        ("bad.resampled_stability [[]] a f", "empty cluster sample"),
        ("bad.resampled_stability [] a f", "at least one replicate"),
        ("bad.bootstrap_stability 17 2 [1] f", "cluster labels"),
        ("bad.bootstrap_stability 0 2 a f", "seed outside"),
        ("bad.bootstrap_agreement 17 0 a f", "at least one replicate"),
        ("x.cluster_sweep [1] (\\k rows -> [1])", "cluster labels"),
        (
            "x.bootstrap_agreement 17 1 a (\\rows -> [1])",
            "cluster labels",
        ),
        ("a.cluster_stability [[0]]", "cluster labels"),
        (
            "a.cluster_stability_by broken mean [a]",
            "comparison labels",
        ),
        (
            "a.cluster_stability_by pairwise_rand (\\xs -> 0.0/0.0) [a]",
            "finite",
        ),
    ] {
        let result = execute(&format!("{USE}{data}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
