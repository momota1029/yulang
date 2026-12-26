//! Self-organizing maps on rectangular and hexagonal grids.
use super::{RunError, execute, roots};

const USE: &str = r#"use std::bioc::som::*
use std::bioc::delayed::*
use std::bioc::sparse::*
my x = [[1.0],[2.0],[9.0],[22.0],[26.0],[30.0]]
my initial = [[0.0],[8.0],[21.0],[31.0]]
my g = rectangular_grid 4 1
"#;

#[test]
fn distinguish_unit_geometry_from_observation_distances() {
    let src = r#"my a = rectangular_grid 3 2
my b = hexagonal_grid 3 2
(a.som_distance 0 4,a.som_distance 0 5,g.toroidal_grid.som_distance 0 3)
(b.som_distance 0 4,b.som_distance 0 5 > 1.7,b.som_distance 0 5 < 1.8)
(b.som_positions[0],b.som_positions[3][0],b.som_distances[0][2])
(som_schedule 4 1.5 0.0,som_schedule 1 1.5 0.0)
(som_gaussian 0.0 0.0,som_gaussian 0.0 1.0,som_bubble 1.0 1.0,som_bubble 1.0 1.1)
my f = (sparsify x).batch_som g [1.0] initial
f.codes
(f.labels,f.som_counts,f.som_plane 0,f.som_u_matrix)
my model = x.seeded_som 712 g [0.5,0.0]
(model.indices,model.fit.labels)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "(1.0, 2.0, 1.0)",
            "(1.0, true, true)",
            "([0.5, 0.0], 0.0, 2.0)",
            "([1.5, 1.0, 0.5, 0.0], [1.5])",
            "(1.0, 0.0, 1.0, 0.0)",
            "[[4.0], [12.0], [21.75], [26.0]]",
            "([0, 0, 1, 2, 3, 3], [[2, 1, 1, 2]], [[4.0, 12.0, 21.75, 26.0]], [[8.0, 17.75, 14.0, 4.25]])",
            "([3, 1, 0, 2], [2, 1, 3, 0, 0, 0])",
        ]
    );
}

#[test]
fn read_each_row_once_per_epoch_and_once_at_projection() {
    let src = r#"my $reads = 0
my getter i j =
    &reads += 1
    1.0*(10*i+j)
my m = delayed 7 2 getter
my init = [[0.0,1.0],[60.0,61.0],[10.0,11.0]]
my grid = rectangular_grid 3 1
my f = m.batch_som grid [0.0,0.0] init
($reads,f.labels,f.sizes,f.topographic_error == just(3.0/7))
f.codes
my a = m.online_som grid [0.0] [0.0] init
($reads,a.labels,a.sizes,a.topographic_error == just(4.0/7))
my b = m.project_som a
($reads,b.labels,b.sizes,b.topographic_error == just(4.0/7))
my zero r d = 0.0
(m.batch_som_by zero grid [0.0] init).codes"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "(42, [0, 0, 2, 2, 1, 1, 1], [2, 3, 2], true)",
            "[[5.0, 6.0], [50.0, 51.0], [25.0, 26.0]]",
            "(70, [0, 2, 2, 2, 1, 1, 1], [1, 3, 3], true)",
            "(84, [0, 2, 2, 2, 1, 1, 1], [1, 3, 3], true)",
            "[[0.0, 1.0], [60.0, 61.0], [10.0, 11.0]]",
        ]
    );
}

#[test]
fn singleton_and_unoccupied_units_keep_explicit_meanings() {
    let src = r#"my one = [[1.0],[2.0],[3.0]].batch_som (hexagonal_grid 1 1) [1.0] [[0.0]]
(one.codes,one.som_counts,one.topographic_error == nil,one.som_u_matrix)
my y = [[-1.0],[1.0],[1.0]]
my fit = y.batch_som (rectangular_grid 3 1) [0.0] [[-1.0],[1.0],[90.0]]
(fit.codes,fit.sizes)
my held = [[0.0],[90.0]].project_som fit
(held.codes,held.labels,held.sizes)
my online = y.online_som_by som_gaussian (rectangular_grid 1 1) [0.0] [0.5] [[1.0]]
online.codes"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([[2.0]], [[3]], true, [[0.0]])",
            "([[-1.0], [1.0], [90.0]], [1, 2, 0])",
            "([[-1.0], [1.0], [90.0]], [0, 2], [1, 0, 1])",
            "[[0.75]]",
        ]
    );
}

#[test]
fn require_valid_schedules_geometry_and_weights() {
    for (call, reason) in [
        ("rectangular_grid 0 2", "invalid SOM dimensions"),
        ("g.som_distance 4 0", "index out of bounds"),
        ("x.batch_som g [] initial", "empty SOM schedule"),
        ("x.batch_som g [-1.0] initial", "invalid SOM radius"),
        ("x.batch_som g [0.0] [[0.0]]", "number of SOM codes"),
        ("x.online_som g [0.0] [] initial", "unequal column lengths"),
        ("x.online_som g [0.0] [1.5] initial", "probability outside"),
        (
            "x.batch_som_by (\\r d -> -1.0) g [1.0] initial",
            "probability outside",
        ),
        (
            "(x.batch_som g [1.0] initial).som_plane 1",
            "index out of bounds",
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
fn draw_empty_cells_and_validate_component_names_before_plotting() {
    let setup = r#"use std::mark::clusters::*
my data = [[0.0,0.0],[0.0,0.0]]
my one = data.batch_som (rectangular_grid 1 1) [0.0] [[0.0,0.0]]
my two = data.batch_som (hexagonal_grid 2 1) [0.0] data
my keys = ["a","b"]
"#;
    let checks = r##"my a = one.som_overview
my b = one.som_components 0 1 keys
my c = two.som_components_at 0.2 0 1 keys
(two.sizes,a.width == b.width,c.height > 0.0)
(std::text::str::contains c.contents "#1",std::text::str::contains b.contents "center 0")"##;
    assert_eq!(
        roots(&format!("{USE}{setup}{checks}")),
        ["([2, 0], true, true)", "(true, true)"]
    );
    for (call, reason) in [
        ("one.som_components 1 1 keys", "distinct SOM components"),
        (
            "one.som_components 0 1 [\"x\",\"x\"]",
            "duplicate identifier",
        ),
        ("one.som_components_at 0.0 1 0 keys", "finite positive"),
    ] {
        let result = execute(&format!("{USE}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
