//! Drawing local changes and comparing the same rows over a set of k.
use super::{RunError, execute, roots};

const SETUP: &str = r#"use std::bioc::manifold::*
use std::mark::manifold::*
my x = [[0.0,0],[1.0,0],[2.0,0.5],[4.0,1],[9.0,1],[10.0,1.5],[11.0,2]]
my y = [[0.0,0],[1.0,0],[10.0,1.5],[4.0,1],[2.0,0.5],[9.0,1],[11.0,2]]
my labels = ["A","A","B","A","C","B","C"]
my ids = ["a","b","c","d","e","f","g"]
my pairs = [(0,1),(1,2),(3,4)]
my delta = x.neighborhood_changes 2 0 y
my scores = x.embedding_sweep [2,1,3] y
my strict = x.embedding_sweep [3,1,2] x
"#;

#[test]
fn maps_share_groups_and_accept_a_collapsed_axis_or_a_single_neighbor() {
    let body = r#"my z = [[0.0,0],[0.0,0],[0.0,0],[0.0,0],[0.0,0],[0.0,0],[0.0,0]]
my a = x.map_tracks "left" "right" labels [] z
my b = x.map_comparison "left" "right" labels z
a.contents == b.contents
(a.width,a.height)
my c = x.neighborhood_map_at ids "left" "right" delta z
my one = z.neighborhood_changes 1 0 z
my d = z.neighborhood_map_at ids "Z" "Z" one z
my e = z.neighborhood_map "Z" "Z" one z
my f = one.rank_plot
my g = one.rank_plot_at ids
my h = [scores[1]].preservation_plot
[c,d,e,f,g,h].map: \p -> p.width == 38000.0 and p.height > 0.0 and p.contents.len > 0
f.contents == g.contents
e.contents == d.contents"#;
    assert_eq!(
        roots(&format!("{SETUP}{body}")),
        [
            "true",
            "(38000.0, 16980.0)",
            "[true, true, true, true, true, true]",
            "false",
            "false"
        ]
    );
}

#[test]
fn shape_is_independent_of_overflowing_or_tiny_coordinate_spans() {
    let body = r#"my tiny = [[-1.0e-307,0],[1.0e-307,0],[0.0,1.0e-307]]
my large = [[-1.0e308,0],[1.0e308,0],[0.0,1.0e308]]
my regular = [[-1.0,0],[1.0,0],[0.0,1.0]]
my picture rows = rows.map_tracks "X" "Y" ["a","a","b"] [(0,1),(1,2)] rows
(picture tiny).contents == (picture regular).contents
(picture large).contents == (picture regular).contents"#;
    assert_eq!(roots(&format!("{SETUP}{body}")), ["true", "true"]);
}

#[test]
fn aggregate_curves_accept_subsets_permutations_and_repeated_levels() {
    let body = r#"my a = x.embedding_sweep_at [1,2,3] [2,1,2] y
my b = x.embedding_sweep_at [3,1,2,1,3] [2,1,2] y
my c = x.embedding_sweep_at [2,3,1,1] [2,1,2] x
a.preservation_plot.contents == b.preservation_plot.contents
my first = a.retention_comparison "X" "Y" c
my second = b.retention_comparison "X" "Y" c
first.contents == second.contents
first.contents == a.preservation_plot.contents"#;
    assert_eq!(roots(&format!("{SETUP}{body}")), ["true", "true", "false"]);
}

#[test]
fn two_display_axes_do_not_remove_a_held_out_third_axis_error() {
    let src = r#"use std::mark::manifold::*
use std::bioc::procrustes::*
my x = [[0.0,0,0],[1.0,0,0],[0.0,1,0],[1.0,1,0],[2.0,1,0]]
my y = [[0.0,0,0],[1.0,0,0],[0.0,1,0],[1.0,1,0],[2.0,1,9]]
my same = x.procrustes_at [0,1,2,3] x
my changed = x.procrustes_at [0,1,2,3] y
same.coordinates == changed.coordinates
changed.residuals[4]
my a = same.procrustes_plot 0 1
my b = changed.procrustes_plot 0 1
a.contents == b.contents"#;
    assert_eq!(roots(src), ["true", "9.0", "false"]);
    for (call, reason) in [
        ("changed.procrustes_plot 0 0", "two distinct"),
        ("changed.procrustes_plot 0 3", "out of bounds"),
        (
            r#"changed.procrustes_plot_at ["u","v"] 0 2"#,
            "number of axis labels",
        ),
    ] {
        let result = execute(&format!("{src}\n{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

#[test]
fn reject_wrong_rows_invalid_edges_and_contradictory_sweeps() {
    let broken = r#"my ids2 = ["a","a","b","c","d","e","f"]
my wrong = x.embedding_sweep_at [1,2,3] [4,5,6] y
my incompatible = [scores[0],strict[2]]
"#;
    for (call, reason) in [
        (r#"x.map_tracks "a" "b" labels [(1,7)] y"#, "out of bounds"),
        (r#"x.map_tracks "a" "b" labels [(1,1)] y"#, "to itself"),
        (
            r#"x.map_comparison "a" "b" labels [[1.0,2]]"#,
            "unmatched map rows",
        ),
        (
            r#"x.map_comparison "a" "b" labels [[1.0]]"#,
            "two map coordinates",
        ),
        (r#"x.map_comparison "a" "b" ["a"] y"#, "column lengths"),
        (
            r#"x.neighborhood_map_at ids2 "a" "b" delta y"#,
            "duplicate identifier",
        ),
        (
            r#"[[0.0,1.0]].neighborhood_map "a" "b" delta y"#,
            "sizes differ",
        ),
        ("delta.rank_plot_at [\"a\"]", "number of axis labels"),
        (
            r#"scores.retention_comparison "a" "b" wrong"#,
            "unmatched embedding",
        ),
        (
            r#"scores.retention_comparison "a" "b" [strict[0]]"#,
            "unmatched embedding",
        ),
        (
            "[scores[0],wrong[1]].preservation_plot",
            "unmatched embedding queries",
        ),
        ("incompatible.preservation_plot", "conflicting duplicate"),
        ("preservation_plot []", "empty embedding"),
    ] {
        let result = execute(&format!("{SETUP}{broken}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
