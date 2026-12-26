//! Classical and weighted principal coordinates.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::stats::distance::*
use std::stats::ordination::*
my x = [[0.0,0.0],[3.0,0.0],[3.0,4.0],[0.0,4.0]]
my space = with_metric euclidean x
my city = with_metric manhattan x
"#;

#[test]
fn right_triangle_and_supplementary_points_recover_the_original_geometry() {
    let code = r#"my f = pcoa_rows 2 x
f.eigenvalues[0]
f.eigenvalues[1]
f.stress
(f.pcoa_distances)[0][2]
(f.pcoa_residuals space)[1]
my new = f.project_pcoa [[2.5,2.5,2.5,2.5],[0.0,3.0,5.0,4.0]]
new[0][0]
new[0][1]
euclidean new[1] f.coordinates[0]
my g = pcoa 1 space
g.positive_goodness
(g.project_pcoa (distance_matrix space))[0][0]-g.coordinates[0][0]
my a = pcoa_rows 1 [[0.0],[1.0e-154]]
a.eigenvalues[0]/1.0e-308"#;
    close(
        &format!("{USE}{code}"),
        &[16.0, 9.0, 0.0, 5.0, 0.0, 0.0, 0.0, 0.0, 0.64, 0.0, 0.5],
    );
}

#[test]
fn project_distant_points_before_the_squared_distances_lose_their_difference() {
    // With two points a distance s apart, the coordinate toward the
    // second point is (d0^2-d1^2)/(2s) regardless of the axis sign.
    let code = r#"my f = pcoa_rows 1 [[0.0],[2.0]]
my a = f.project_pcoa [[10000000000000000.0,9999999999999998.0],[1.0e300,1.0e300]]
a[0][0]*f.coordinates[1][0]/1.0e16
a[1][0]
my g = pcoa_rows 1 [[0.0],[1.0e-154]]
my b = g.project_pcoa [[1.0,0.0],[0.0,1.0],[1.0e300,1.0e300]]
b[0][0]*g.coordinates[1][0]
b[1][0]*g.coordinates[1][0]
b[2][0]
my h = pcoa_rows 1 [[0.0],[1.0]]
my c = h.project_pcoa [[1.0e155,1.0000000000000002e155]]
c[0][0]/1.0e155*h.coordinates[0][0]/(1.0000000000000002e155-1.0e155)"#;
    close(&format!("{USE}{code}"), &[1.0, 0.0, 0.25, -0.25, 0.0, 0.5]);
}

#[test]
fn signed_axes_and_lingoes_distinguish_changed_and_original_distances() {
    let code = r#"my f = pcoa 3 city
f.eigenvalues[0]
f.eigenvalues[1]
f.eigenvalues[3]
f.goodness
f.positive_goodness
my d = euclidean f.coordinates[0] f.coordinates[1]
my e = euclidean f.negative_coordinates[0] f.negative_coordinates[1]
d*d-e*e
my fixed = pcoa_lingoes 3 city
fixed.correction
fixed.corrected_stress
fixed.stress
my w = weighted_pcoa_lingoes [1.0,2.0,3.0,4.0] 3 city
w.correction
w.corrected_stress
w.stress
my a = weighted_pcoa [1.0,2.0,3.0,4.0] 2 city
a.goodness
my b = weighted_pcoa [3.0,6.0,9.0,12.0] 2 city
b.eigenvalues[0]/a.eigenvalues[0]
euclidean a.coordinates[1] b.coordinates[1]"#;
    close(
        &format!("{USE}{code}"),
        &[
            28.0,
            21.0,
            -12.0,
            49.0 / 61.0,
            1.0,
            9.0,
            12.0,
            0.0,
            0.4550041449712052,
            12.0,
            0.0,
            0.4550041449712052,
            0.8108915432066878,
            3.0,
            0.0,
        ],
    );
}

#[test]
fn mixed_columns_and_duplicate_rows_use_only_the_available_axes() {
    let code = r#"use std::stats::methods::*
use std::stats::dataframe::*
my tab = dataframe [int_column "size" [20,30,90,100],str_column "unit" ["A","A","B","B"],
    bool_column "open" [false,false,true,true]]
my f = tab.gower.pcoa 3
(f.dimensions,f.positive,f.negative)
(f.stress < 0.00001, f.goodness < f.positive_goodness)
my fixed = tab.gower.pcoa_lingoes 2
(fixed.negative,fixed.correction > 0.0)
my rows = [[1.0],[1.0],[2.0],[2.0]]
my g = rows.pcoa_rows 3
(g.dimensions,g.positive,g.negative)
(builtin::length g.coordinates,builtin::length g.negative_coordinates[0])
g.project_pcoa []"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "(2, 2, 1)",
            "(true, true)",
            "(0, true)",
            "(1, 1, 0)",
            "(4, 0)",
            "[]",
        ]
    );
}

#[test]
fn reject_missing_pairs_invalid_weights_and_unrepresentable_spectra() {
    let code = r#"use std::stats::dataframe::*
use std::stats::gower::*
my s = gower: dataframe [bool_column "y" [true,false,false]]
"#;
    for (call, reason) in [
        ("pcoa 2 s", "no comparable Gower columns"),
        ("pcoa 0 space", "1 to n-1 axes"),
        ("pcoa 4 space", "1 to n-1 axes"),
        ("weighted_pcoa [1.0] 2 space", "number of PCoA weights"),
        (
            "weighted_pcoa [1.0,0.0,1.0,1.0] 2 space",
            "positive PCoA weights",
        ),
        (
            "weighted_pcoa [1.0,1.0e308,1.0e-307,2.0] 1 space",
            "weight ratio underflow",
        ),
        ("pcoa_rows 1 [[1.0],[1.0]]", "all PCoA distances"),
        ("pcoa_rows 1 [[0.0],[1.0e200]]", "spectrum outside float"),
        ("pcoa_rows 1 [[0.0],[1.0e-200]]", "spectrum outside float"),
        (
            "(pcoa 2 space).project_pcoa [[3.0]]",
            "wrong PCoA distance count",
        ),
        (
            "(pcoa 2 space).project_pcoa [[0.0,-1.0,1.0,2.0]]",
            "finite nonnegative distance",
        ),
        ("pcoa_residuals s (pcoa 1 space)", "wrong PCoA point count"),
    ] {
        let result = execute(&format!("{USE}{code}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
