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

#[test]
fn scan_and_projection_skip_all_previously_chosen_pairs() {
    let code = r#"use std::stats::methods::*
my $reads = 0
my measured a b =
    if not (a[0] < b[0]): builtin::abort "noncanonical distance query"
    &reads += 1
    b[0]-a[0]
my road = with_metric measured ((0..<10).map: \i -> [1.0*i])
my cover = road.farthest_landmarks 4 4
cover.landmarks
cover.radii
cover.nearest
cover.distances
$reads
my f = road.landmark_pcoa cover.landmarks 1
$reads
my sample = f.project_landmarks [1,6,0,9,6] road
$reads
(builtin::length sample,euclidean sample[1] sample[4])
my all = f.landmark_positions road
$reads
(euclidean all[0] sample[2],euclidean all[6] sample[4])
f.project_landmarks [] road
$reads"#;
    // 9+8+7+6 reads to select anchors. Fit on 6 pairs. Three requested
    // rows are not anchors, including one repeated query. Projecting all
    // rows reads 6*4 more distances. No new reads for an empty query.
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "[4, 9, 0, 2]",
            "[5.0, 4.0, 2.0, 2.0]",
            "[0, 0, 2, 4, 4, 4, 4, 9, 9, 9]",
            "[0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 2.0, 2.0, 1.0, 0.0]",
            "30",
            "36",
            "48",
            "(5, 0.0)",
            "72",
            "(0.0, 0.0)",
            "[]",
            "72",
        ]
    );
}

#[test]
fn virtual_billion_points_need_only_the_landmarks_and_requested_rows() {
    let code = r#"use std::stats::methods::*
use std::stats::sample::*
struct avenue {size:int} with:
    impl Dissimilarity:
        pub s.point_count = s.size
        pub s.distance_of pair = 1.0*(pair[1]-pair[0])
my road = avenue {size:1000000000}
my ids = (sample_indices 71 5 road.size).values
my f = road.landmark_pcoa ids 1
my xy = f.project_landmarks [999999999,0,ids[3],1] road
euclidean xy[0] xy[1]
euclidean xy[2] f.fit.coordinates[3]
euclidean xy[0] xy[3]"#;
    close(&format!("{USE}{code}"), &[999999999.0, 0.0, 999999998.0]);
}

#[test]
fn corrected_anchors_reuse_fitted_coordinates_and_zero_ties_are_distinct() {
    let code = r#"my fit = weighted_landmark_pcoa_lingoes [1,2,3,4] [2,3,1,0] 3 city
fit.fit.correction
my selected = project_landmarks [0,1,2,3] city fit
euclidean selected[2] fit.fit.coordinates[0]
euclidean selected[0] fit.fit.coordinates[3]
euclidean selected[0] selected[2]
my flat = with_metric euclidean [[1.0],[1.0],[1.0],[1.0]]
my c = farthest_landmarks 2 4 flat
c.landmarks[0]
c.landmarks[1]
c.landmarks[2]
c.landmarks[3]
c.nearest[3]
c.radii[0]"#;
    close(
        &format!("{USE}{code}"),
        &[12.0, 0.0, 0.0, 73.0_f64.sqrt(), 2., 0., 1., 3., 3., 0.],
    );
}

#[test]
fn landmark_methods_check_ids_axes_and_source_size() {
    for (call, reason) in [
        ("farthest_landmarks 0 5 city", "invalid landmark count"),
        ("farthest_landmarks 4 1 city", "invalid starting landmark"),
        ("landmark_pcoa [0] 1 city", "2 to n PCoA landmarks"),
        ("landmark_pcoa [2,-1] 1 city", "invalid landmark index"),
        ("landmark_pcoa [2,0,2] 1 city", "repeated landmark index"),
        ("landmark_pcoa [2,0] 2 city", "1 to n-1 axes"),
        (
            "weighted_landmark_pcoa [1.0] [2,0] 1 city",
            "number of PCoA weights",
        ),
        (
            "(landmark_pcoa [2,1] 1 city).project_landmarks [0,4] city",
            "invalid landmark projection index",
        ),
        (
            "(landmark_pcoa [2,1] 1 city).landmark_positions (with_metric manhattan [[2.0]])",
            "wrong landmark source size",
        ),
    ] {
        let result = execute(&format!("{USE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

#[test]
fn validate_on_new_pairs_in_input_units_without_reading_other_points() {
    let code = r#"my $reads = 0
my measured a b =
    &reads += 1
    euclidean a b
my row_space = with_metric measured [[0.0,0,0],[1.0,0,0],[0.0,1,0],
    [0.0,0,1],[0.0,0,3],[1.0,0,1],[0.0,0,1]]
my f = landmark_pcoa [1,0,2] 2 row_space
my held = f.validate_landmarks [4,3,5] row_space
$reads
held.rmse
case held.stress:
    just value -> value
    nil -> -1.0
my p = held.pairs[0]
held.ids[p.first]
held.ids[p.second]
p.original
p.displayed
my flat = validate_landmarks [3,6] row_space f
$reads
flat.rmse
case flat.stress:
    just value -> -1.0
    nil -> 0.0"#;
    // The three projected distances are 0, 1 and 1. The original
    // distances are 2, sqrt(5) and 1. The stress denominator is 10.
    let sse = 4.0 + (5.0_f64.sqrt() - 1.0).powi(2);
    close(
        &format!("{USE}{code}"),
        &[
            15.0,
            (sse / 3.).sqrt(),
            (sse / 10.).sqrt(),
            4.0,
            3.0,
            2.0,
            0.0,
            22.0,
            0.0,
            0.0,
        ],
    );
}

#[test]
fn validation_rejects_reused_points_and_overlapping_training_sets() {
    for (ids, reason) in [
        ("[]", "at least two validation points"),
        ("[1]", "at least two validation points"),
        ("[3,1,3]", "repeated validation index"),
        ("[3,2]", "validation set includes a landmark"),
        ("[3,4]", "invalid landmark validation index"),
    ] {
        let code = format!("{USE}(landmark_pcoa [2,0] 1 city).validate_landmarks {ids} city");
        let result = execute(&code, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{code}\n{result:?}"
        );
    }
}
