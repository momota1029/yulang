//! Candidate signs, exemplar refinement and bounded affinity propagation.
use super::{RunError, execute, roots};

const USE: &str = r#"use std::bioc::affinity::*
use std::bioc::delayed::*
my x = [[0.0],[1.0],[2.0],[4.0],[6.0],[8.0],[17.0]]
my summary(r:affinity_result) = case r.fit:
    nil -> ([],[],[],[],0.0)
    just f -> (f.exemplars,f.labels,f.representatives,f.sizes,f.net_similarity)
"#;

#[test]
fn median_excludes_diagonal_and_each_coordinate_is_read_once() {
    let src = r#"my $count = 0
my read i j =
    &count += 1
    x[i][j]
my m = delayed 7 1 read
my s = m.affinity_similarities
($count,s.affinity_preference 0.5,s[2])
my p = (0..<7).map: \_ -> -25.0
my a = s.affinity_with 0.75 12 220 p
(a.converged,a.iterations,a.candidates)
summary a
summary m.affinity_propagation
$count"#;
    let fit = "([1, 4, 6], [0, 0, 0, 1, 1, 1, 2], [1, 1, 1, 4, 4, 4, 6], [3, 3, 1], -85.0)";
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "(7, -25.0, [-4.0, -1.0, 0.0, -4.0, -16.0, -36.0, -225.0])",
            "(true, 21, [1, 4, 6])",
            fit,
            fit,
            "14",
        ]
    );
}

#[test]
fn no_evidence_differs_from_nonempty_provisional_and_singleton_fits() {
    let src = r#"my zeros = [[0.0],[0.0],[0.0]]
my tied = zeros.affinity_propagation
(tied.converged,tied.iterations,tied.candidates)
summary tied
summary ([[9.0]].affinity_at 3.0)
summary (zeros.affinity_at 1.0)
my s = [[99.0,1,1],[1.0,99,-3],[4.0,4,99]]
my first = s.affinity_with 0.5 12 1 [0.0,2,-1]
(first.converged,first.iterations,first.candidates)
summary first
my later = s.affinity_with 0.5 5 20 [0.0,2,-1]
(later.converged,later.iterations,later.candidates)
summary later"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "(false, 1, [])",
            "([], [], [], [], 0.0)",
            "([0], [0], [0], [1], 3.0)",
            "([0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 1, 1], 3.0)",
            "(false, 1, [1])",
            "([1], [0, 0, 0], [1, 1, 1], [3], 7.0)",
            "(true, 5, [1])",
            "([1], [0, 0, 0], [1, 1, 1], [3], 7.0)",
        ]
    );
}

#[test]
fn apply_damping_when_the_raw_difference_would_overflow() {
    let src = r#"my s = [[0.0,-1.0e308],[0.0,0.0]]
my a = s.affinity_with 0.75 8 1 [1.0e308,0.0]
(a.evidence[0] == 5.0e307,a.evidence[1],a.candidates)"#;
    assert_eq!(roots(&format!("{USE}{src}")), ["(true, 0.0, [0])"]);
}

#[test]
fn validate_message_controls_and_the_shape_of_the_similarity_matrix() {
    let setup = r#"my s = [[0.0,-1],[-1.0,0]]
my p = [0.0,0.0]
"#;
    for (call, reason) in [
        ("s.affinity_with 0.49 5 30 p", "affinity damping"),
        ("s.affinity_with 1.0 5 30 p", "affinity damping"),
        ("s.affinity_with 0.5 0 30 p", "iteration count"),
        ("s.affinity_with 0.5 5 0 p", "iteration count"),
        ("s.affinity_from [0.0]", "number of preferences"),
        ("s.affinity_from [1.0/0.0,0.0]", "finite values"),
        ("x.affinity_preference 0.5", "must be square"),
        ("x.affinity_quantile 1.1", "probability outside"),
    ] {
        let result = execute(&format!("{USE}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
