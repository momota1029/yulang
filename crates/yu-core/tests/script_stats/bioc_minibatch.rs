//! Incremental training must keep the classifier fixed inside a batch.
use super::{RunError, execute, roots};

const USE: &str = r#"use std::bioc::minibatch::*
use std::bioc::delayed::*
use std::bioc::sparse::*
my start = [[0.0],[10.0]].start_minibatch
"#;

#[test]
fn classify_against_the_snapshot_and_keep_empty_centers() {
    let src = r#"my x = [[-6.0],[4.0]]
my a = x.update_minibatch start
my b = x.minibatch_pass 1 start
(a.centers,a.counts,a.steps)
(b.centers,b.counts,b.steps)
(start.centers,start.counts,start.steps)
my y = sparsify [[1.0],[4.0],[6.0],[9.0],[10.0]]
my q = y.assign_centers start.centers
(q.labels,q.sizes,q.squared_distances,q.withinss,q.inertia)
my u = y.minibatch_kmeans 17 5 4 2
(u.seed,u.centers,u.state.counts,u.labels,u.sizes,u.withinss,u.inertia)
my seed = y.kmeans_pp 17 2
my v = y.minibatch_kmeans_from seed.seed 5 4 seed.centers
(v.seed,v.centers,v.inertia)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([[-1.0], [10.0]], [2, 0], 1)",
            "([[-6.0], [4.0]], [1, 1], 2)",
            "([[0.0], [10.0]], [0, 0], 0)",
            "([0, 0, 1, 1, 1], [2, 3], [1.0, 16.0, 16.0, 1.0, 0.0], [17.0, 17.0], 34.0)",
            "(1449843756, [[7.25], [3.25]], [12, 8], [1, 1, 0, 0, 0], [3, 2], [12.1875, 5.625], 17.8125)",
            "(1449843756, [[7.25], [3.25]], 17.8125)",
        ]
    );
}

#[test]
fn continue_from_state_without_visiting_unselected_rows() {
    let src = r#"my $reads = 0
my read i j =
    &reads += 1
    1.0*(10*i+j)
my x = delayed 1000000000 2 read
my state = [[0.0,0.0],[8.0e9,8.0e9]].start_minibatch
my a = x.train_minibatches 127 3 7 state
($reads,a.seed,a.state.counts,a.state.steps)
my b = x.train_minibatches a.seed 2 7 a.state
($reads,b.seed,b.state.counts,b.state.steps)
my c = x.train_minibatches 127 5 7 state
($reads,c.seed,c.state.counts,c.state.steps)
(b.state.centers[0][0] == c.state.centers[0][0],b.state.centers[1][1] == c.state.centers[1][1])
my same = x.train_minibatches 127 0 7 state
($reads,same.seed,same.state.counts)
my small = delayed 7 2 read
my d = small.minibatch_pass 3 state
($reads,d.counts,d.steps)
my e = small.minibatch_kmeans_from 127 2 3 state.centers
($reads,e.sizes,e.state.counts)
my single = x.kmeans_pp 127 1
($reads,single.indices,single.centers)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "(42, 994703891, [4, 17], 3)",
            "(70, 1850589658, [10, 25], 5)",
            "(140, 1850589658, [10, 25], 5)",
            "(true, true)",
            "(140, 127, [0, 0])",
            "(154, [7, 0], 3)",
            "(180, [7, 0], [6, 0])",
            "(182, [2134488], [[21344880.0, 21344881.0]])",
        ]
    );
}

#[test]
fn compare_distances_without_overflow_and_sample_duplicate_rows_once() {
    let src = r#"my huge = [[1.0e308],[-1.0e308],[1.0e307]]
my small = [[1.0e-300],[-1.0e-300],[1.0e-301]]
my left = [[-1.0e308],[1.0e308]]
my right = [[-1.0e-300],[1.0e-300]]
huge.predict_centers left
small.predict_centers right
(huge.kmeans_pp 17 3).indices
(small.kmeans_pp 17 3).indices
(left.update_minibatch [[0.0]].start_minibatch).centers
([[0.0],[0.0],[0.0],[0.0]].kmeans_pp 71 4).indices
[[5.0]].predict_centers start.centers"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "[1, 0, 1]",
            "[1, 0, 1]",
            "[1, 0, 2]",
            "[1, 0, 2]",
            "[[0.0]]",
            "[0, 2, 3, 1]",
            "[0]",
        ]
    );
}

#[test]
fn reject_invalid_centers_and_non_finite_measurements() {
    let setup = r#"my x = [[0.0],[1.0]]
my bad = minibatch_state {centers:start.centers,counts:[..[1,-2]],steps:1}
"#;
    for (call, reason) in [
        ("x.kmeans_pp 17 3", "invalid number of centers"),
        ("x.train_minibatches 0 2 1 start", "seed outside"),
        ("x.minibatch_pass 0 start", "minibatch size"),
        ("x.minibatch_kmeans 17 0 1 2", "at least one minibatch"),
        ("x.update_minibatch bad", "negative minibatch count"),
        ("x.predict_centers [[1.0,2.0]]", "wrong center width"),
        (
            "([[1.0e308]].assign_centers [[0.0]]).inertia",
            "squared distance overflow",
        ),
        (
            "(delayed 1 1 (\\i j -> 1.0/0.0)).update_minibatch start",
            "nonfinite matrix entry",
        ),
    ] {
        let result = execute(&format!("{USE}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

#[test]
fn public_import_and_seeded_draw_preserve_the_starting_state() {
    // Compile the same public scripts as the CLI and Playground, not copies
    // of the training body. Importing the module must not need a call site.
    macro_rules! fixture {
        ($name:literal, $ext:literal) => {
            include_str!(concat!(
                "../../../../notes/verification/minibatch-import/",
                $name,
                $ext
            ))
        };
    }
    for (source, expected) in [
        (fixture!("import", ".yu"), fixture!("import", ".stdout")),
        (fixture!("seeded", ".yu"), fixture!("seeded", ".stdout")),
    ] {
        let mut output = Vec::new();
        execute(source, &mut output).unwrap();
        assert_eq!(String::from_utf8(output).unwrap(), expected);
    }
}
