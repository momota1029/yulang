//! Geometric and numerical contracts independent of PDF layout.
use super::{RunError, close, execute, roots};

const SETUP: &str = r#"use std::mark::drawing::*
use std::mark::pcatools::*
my size = pt 20 10
my corners = [pt 0 0,pt 20 0,pt 0 10,pt 20 10,pt 5 5,pt 0 0,pt 10 10]
"#;

const PROFILE: &str = r#"use std::bioc::*
use std::bioc::pcatools::*
use std::mark::pcatools::*
my e = summarized ["blank","b","a","c"] ["m","n","o","p"] [[1,1,1,1],[-1,1,0,0],[0,0,-2,2],[1,-1,0,0]]
my fit = assay_pca(remove_var=just 0.25,rank=just 2,0,e)
"#;

#[test]
fn a_panel_uses_its_own_axis_for_spread_and_the_short_side_for_expansion() {
    let src = r#"my spec = geom_encircle(s_shape=1,spread=0.25,expand=0.1)
my coords ps = ps.map: \p -> (p.x,p.y)
coords: spec.encircle_controls size [pt 20 10,pt 20 10]
my plain = geom_encircle(s_shape=1,spread=0.25,expand=0)
coords: plain.encircle_controls size [pt 2 5,pt 12 5,pt 10 5]
coords: encircle_controls size corners plain
my closed = encircle_path size corners plain
my opened = (geom_encircle(s_open=true,s_shape=1,expand=0)).encircle_path size corners
(closed.steps.map(\s -> s.command), opened.steps.map(\s -> s.command))"#;
    assert_eq!(
        roots(&format!("{SETUP}{src}")),
        [
            "[(20.0, 6.5), (26.0, 10.0), (20.0, 13.5), (14.0, 10.0)]",
            "[(2.0, 5.0), (8.0, 7.5), (12.0, 5.0), (8.0, 2.5)]",
            "[(20.0, 10.0), (0.0, 10.0), (0.0, 0.0), (20.0, 0.0)]",
            r#"(["M", "L", "L", "L", "Z"], ["M", "L", "L", "L"])"#,
        ]
    );
}

#[test]
fn oblique_lines_get_a_width_after_scaling_to_a_rectangular_panel() {
    let src = r#"my spec = geom_encircle(s_shape=1,expand=0)
my controls xs = spec.encircle_controls (pt 400 240) xs
my shape = controls [pt 10 10,pt 20 20,pt 30 30,pt 40 40,pt 50 50]
my bent = controls [pt 10 10,pt 30 30.000001,pt 50 50]
shape[0].x
shape[1].x
shape[1].y
shape[2].x
shape[3].x
shape[3].y
builtin::length bent"#;
    // The panel-normalized direction is (3,-5) / sqrt(34).
    let dx = 200.0 / 34.0_f64.sqrt();
    let dy = 72.0 / 34.0_f64.sqrt();
    close(
        &format!("{SETUP}{src}"),
        &[50.0, 30.0 + dx, 30.0 - dy, 10.0, 30.0 - dx, 30.0 + dy, 3.0],
    );
}

#[test]
fn open_outlines_cross_the_vertex_mean_height_before_the_first_point() {
    let src = r#"my spec = geom_encircle(s_shape=1,s_open=true,expand=0)
my panel = pt 400 240
my top = pt 196 20
my ps = [top,pt 225 177,pt 50 128,pt 354 103,pt 138 220]
my xs dots = (spec.encircle_controls panel dots).map: \p -> p.x
xs ps
xs (ps+[top,top,top,top])
xs [pt 380 120,pt 210 204,pt 30 120,pt 210 36]"#;
    // Duplicates change the center for expansion but never move the
    // break. A vertex on the ray is the last point, not the first.
    let positions = "[225.0, 138.0, 50.0, 196.0, 354.0]";
    assert_eq!(
        roots(&format!("{SETUP}{src}")),
        [positions, positions, "[210.0, 30.0, 210.0, 380.0]"]
    );
}

#[test]
fn spline_weights_interpolate_approximate_and_keep_both_open_endpoints() {
    let src = r#"my curve = (geom_encircle(expand=0)).encircle_path size corners
my approx = (geom_encircle(expand=0,s_shape=2)).encircle_path size corners
my opened = (geom_encircle(expand=0,s_shape=2,s_open=true)).encircle_path size corners
my moved = corners.map: \p -> offset p 8 (-3)
my other = (geom_encircle(expand=0)).encircle_path size moved
my mid = curve.steps[16].points[0]
my first = approx.steps[0].points[0]
my end = opened.steps[(builtin::length opened.steps)-1].points[0]
mid.x
mid.y
first.x
first.y
opened.steps[0].points[0].x
opened.steps[0].points[0].y
end.x
end.y
other.steps[16].points[0].x
other.steps[16].points[0].y"#;
    close(
        &format!("{SETUP}{src}"),
        &[
            10.0,
            10.9375,
            50.0 / 3.0,
            25.0 / 3.0,
            20.0,
            10.0,
            20.0,
            0.0,
            18.0,
            7.9375,
        ],
    );
}

#[test]
fn profiles_keep_axis_order_source_positions_and_the_full_denominator() {
    let src = r#"my p = fit.loading_profile [1,0] 2
(p.components,p.features,p.indices)
(p.contributions,p.covered)
my q = loading_profile [1] 3 fit
(q.features,q.indices,q.covered)
(q.loadings[0][0] > 0.0,q.loadings[1][0] < 0.0)
(p.features == (fit.biplot_data 1 0 2).features,p.features == (fit.loading_profile [0,1] 2).features)
my a = fit.loading_map [1,0] 2
my b = fit.contribution_plot [1] 3
(a.contents.len > 0,b.contents.len > 0)"#;
    assert_eq!(
        roots(&format!("{PROFILE}{src}")),
        [
            r#"(["PC2", "PC1"], ["a", "b"], [2, 1])"#,
            "([[0.0, 100.0], [50.0, 0.0]], [50.0, 100.0])",
            r#"(["b", "c", "a"], [1, 3, 2], [100.0])"#,
            "(true, true)",
            "(true, true)",
            "(true, true)",
        ]
    );
}

#[test]
fn an_optional_shape_field_does_not_change_the_legacy_score_plots() {
    let src = r#"my rooms = [["id","room","time"],["m","a","T"],["n","a","U"],["o","b","T"],["p","c","T"]]
my f = (e.with_col_data rooms).assay_pca 0
my layer = geom_encircle {}
my plain = f.biplot 0 1 0
my legacy = f.biplot_encircled 1 0 1 0
my curves = biplot_layer layer 1 nil 0 1 0 f
my symbols = f.biplot_layer layer 1 (just 2) 0 1 0
(plain.height < curves.height,legacy.height == curves.height,curves.height < symbols.height)
(legacy.contents == curves.contents,(f.biplot 0 1 0).contents == plain.contents)"#;
    assert_eq!(
        roots(&format!("{PROFILE}{src}")),
        ["(true, true, true)", "(false, true)"]
    );
}

#[test]
fn invalid_layers_axes_and_counts_fail_before_rendering() {
    for (prefix, call, reason) in [
        (SETUP, "geom_encircle(s_shape=2.1)", "shape outside"),
        (SETUP, "geom_encircle(s_shape=0.0/0.0)", "finite values"),
        (SETUP, "geom_encircle(spread=0)", "invalid encircle margin"),
        (
            SETUP,
            "geom_encircle(expand=(-0.01))",
            "invalid encircle margin",
        ),
        (
            SETUP,
            "encircle_path size [] (geom_encircle {})",
            "empty point cloud",
        ),
        (
            SETUP,
            "encircle_path (pt 0 1) corners (geom_encircle {})",
            "finite positive",
        ),
        (
            SETUP,
            "encircle_controls size [pt (1.0/0.0) 2] (geom_encircle {})",
            "finite values",
        ),
        (
            PROFILE,
            "fit.loading_profile [] 1",
            "at least one component",
        ),
        (PROFILE, "fit.loading_map [0,0] 1", "repeated component"),
        (PROFILE, "fit.loading_profile [2] 1", "index out of bounds"),
        (
            PROFILE,
            "fit.contribution_plot [0,1] 4",
            "invalid loading count",
        ),
        (PROFILE, "fit.loading_map [0] 0", "invalid loading count"),
    ] {
        let result = execute(&format!("{prefix}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
