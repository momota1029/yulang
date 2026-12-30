#![cfg(feature = "syntax")]
//! Bundled Yulang statistics via the public script entry. External numerical
//! references for the wider API live in tools/stats/compare.py.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

#[path = "script_stats/anova.rs"]
mod anova;
#[path = "script_stats/arima.rs"]
mod arima;
#[path = "script_stats/bayes.rs"]
mod bayes;
#[path = "script_stats/bayes_lm.rs"]
mod bayes_lm;
#[path = "script_stats/bioc.rs"]
mod bioc;
#[path = "script_stats/bioc_affinity.rs"]
mod bioc_affinity;
#[path = "script_stats/bioc_barnes_hut.rs"]
mod bioc_barnes_hut;
#[path = "script_stats/bioc_bluster.rs"]
mod bioc_bluster;
#[path = "script_stats/bioc_cluster_graphics.rs"]
mod bioc_cluster_graphics;
#[path = "script_stats/bioc_communities.rs"]
mod bioc_communities;
#[path = "script_stats/bioc_compact.rs"]
mod bioc_compact;
#[path = "script_stats/bioc_dmm.rs"]
mod bioc_dmm;
#[path = "script_stats/bioc_ensemble.rs"]
mod bioc_ensemble;
#[path = "script_stats/bioc_exchange.rs"]
mod bioc_exchange;
#[path = "script_stats/bioc_graphs.rs"]
mod bioc_graphs;
#[path = "script_stats/bioc_isomap.rs"]
mod bioc_isomap;
#[path = "script_stats/bioc_manifold.rs"]
mod bioc_manifold;
#[path = "script_stats/bioc_manifold_graphics.rs"]
mod bioc_manifold_graphics;
#[path = "script_stats/bioc_minibatch.rs"]
mod bioc_minibatch;
#[path = "script_stats/bioc_missing.rs"]
mod bioc_missing;
#[path = "script_stats/bioc_neighbors.rs"]
mod bioc_neighbors;
#[path = "script_stats/bioc_pca_graphics.rs"]
mod bioc_pca_graphics;
#[path = "script_stats/bioc_procrustes.rs"]
mod bioc_procrustes;
#[path = "script_stats/bioc_products.rs"]
mod bioc_products;
#[path = "script_stats/bioc_randomized.rs"]
mod bioc_randomized;
#[path = "script_stats/bioc_series.rs"]
mod bioc_series;
#[path = "script_stats/bioc_singular.rs"]
mod bioc_singular;
#[path = "script_stats/bioc_som.rs"]
mod bioc_som;
#[path = "script_stats/bioc_sources.rs"]
mod bioc_sources;
#[path = "script_stats/bioc_sparse.rs"]
mod bioc_sparse;
#[path = "script_stats/bioc_stability.rs"]
mod bioc_stability;
#[path = "script_stats/bioc_storage.rs"]
mod bioc_storage;
#[path = "script_stats/bioc_summaries.rs"]
mod bioc_summaries;
#[path = "script_stats/bioc_tsne.rs"]
mod bioc_tsne;
#[path = "script_stats/bioc_umap.rs"]
mod bioc_umap;
#[path = "script_stats/bioc_vectors.rs"]
mod bioc_vectors;
#[path = "script_stats/bioc_views.rs"]
mod bioc_views;
#[path = "script_stats/bioc_walktrap.rs"]
mod bioc_walktrap;
#[path = "script_stats/categorical.rs"]
mod categorical;
#[path = "script_stats/causal.rs"]
mod causal;
#[path = "script_stats/classification.rs"]
mod classification;
#[path = "script_stats/clustering.rs"]
mod clustering;
#[path = "script_stats/comparisons.rs"]
mod comparisons;
#[path = "script_stats/concentrated.rs"]
mod concentrated;
#[path = "script_stats/count_fitting.rs"]
mod count_fitting;
#[path = "script_stats/covariance.rs"]
mod covariance;
#[path = "script_stats/cox.rs"]
mod cox;
#[path = "script_stats/dataframe.rs"]
mod dataframe;
#[path = "script_stats/design.rs"]
mod design;
#[path = "script_stats/discriminant.rs"]
mod discriminant;
#[path = "script_stats/effects.rs"]
mod effects;
#[path = "script_stats/features.rs"]
mod features;
#[path = "script_stats/figures.rs"]
mod figures;
#[path = "script_stats/fitting.rs"]
mod fitting;
#[path = "script_stats/gap.rs"]
mod gap;
#[path = "script_stats/glm.rs"]
mod glm;
#[path = "script_stats/gof.rs"]
mod gof;
#[path = "script_stats/gower.rs"]
mod gower;
#[path = "script_stats/integration.rs"]
mod integration;
#[path = "script_stats/iv.rs"]
mod iv;
#[path = "script_stats/kalman.rs"]
mod kalman;
#[path = "script_stats/laws.rs"]
mod laws;
#[path = "script_stats/mcmc.rs"]
mod mcmc;
#[path = "script_stats/medoids.rs"]
mod medoids;
#[path = "script_stats/methods.rs"]
mod methods;
#[path = "script_stats/mixed.rs"]
mod mixed;
#[path = "script_stats/model_data.rs"]
mod model_data;
#[path = "script_stats/model_tests.rs"]
mod model_tests;
#[path = "script_stats/nonlinear.rs"]
mod nonlinear;
#[path = "script_stats/normality.rs"]
mod normality;
#[path = "script_stats/optimize.rs"]
mod optimize;
#[path = "script_stats/ordination.rs"]
mod ordination;
#[path = "script_stats/origin.rs"]
mod origin;
#[path = "script_stats/pairs.rs"]
mod pairs;
#[path = "script_stats/panel.rs"]
mod panel;
#[path = "script_stats/plot_data.rs"]
mod plot_data;
#[path = "script_stats/power.rs"]
mod power;
#[path = "script_stats/prediction.rs"]
mod prediction;
#[path = "script_stats/preparation.rs"]
mod preparation;
#[path = "script_stats/random_coefficients.rs"]
mod random_coefficients;
#[path = "script_stats/regression.rs"]
mod regression;
#[path = "script_stats/resampling.rs"]
mod resampling;
#[path = "script_stats/responses.rs"]
mod responses;
#[path = "script_stats/robust_regression.rs"]
mod robust_regression;
#[path = "script_stats/spectral.rs"]
mod spectral;
#[path = "script_stats/splines.rs"]
mod splines;
#[path = "script_stats/stationarity.rs"]
mod stationarity;
#[path = "script_stats/survival.rs"]
mod survival;
#[path = "script_stats/vectors.rs"]
mod vectors;
#[path = "script_stats/weights.rs"]
mod weights;
#[path = "script_stats/windows.rs"]
mod windows;

// As in the streaming fit tests, recursive lowering of callbacks in a debug
// build needs more stack than a default test thread. Keep the Rc image local.
fn execute(source: &str, out: &mut Vec<u8>) -> Result<Vec<String>, RunError> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn_scoped(scope, || {
                Prelude::standard()
                    .unwrap()
                    .compile_script(source.into())
                    .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
                    .run_with_host(out, 64, Host::Preview)
            })
            .unwrap()
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

fn roots(source: &str) -> Vec<String> {
    execute(source, &mut Vec::new()).unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

fn close(source: &str, expected: &[f64]) {
    let got = roots(source);
    assert_eq!(got.len(), expected.len(), "{source}\n{got:?}");
    for (item, &want) in got.iter().zip(expected) {
        let value = item.parse::<f64>().unwrap();
        let tolerance = if want == 0.0 {
            1e-13
        } else {
            2e-11 * want.abs()
        };
        assert!(
            (value - want).abs() <= tolerance,
            "{source}\nexpected {want:e}, got {value:e}"
        );
    }
}

#[test]
fn stable_order_and_interpolation_preserve_input_and_ties() {
    let source = r#"use std::stats::*
my xs = [3,1,3,5,0,2,3]
order xs
rank xs
xs | quantiles [0,0.25,0.5,0.75,1]
histogram [0,1,3,5] xs
xs
(describe [8]).sd
frequencies []"#;
    assert_eq!(
        roots(source),
        [
            "[4, 1, 5, 0, 2, 6, 3]",
            "[5.0, 2.0, 5.0, 7.0, 1.0, 3.0, 5.0]",
            "[0.0, 1.5, 3.0, 3.0, 5.0]",
            "[1, 2, 4]",
            "[3.0, 1.0, 3.0, 5.0, 0.0, 2.0, 3.0]",
            "opt::nil",
            "[]",
        ]
    );
}

#[test]
fn quantiles_share_the_input_order_and_preserve_the_requested_order() {
    let values = roots(
        r#"use std::stats::*
quantiles [] []
my ps = [1.0,0.25,0.0,0.5,0.75,0.25,0.125,0.875,0.5]
my xs = (0..<32769).map: \i ->
    my k = builtin::int_mod (i*i*13+19*i) 17
    if k < 4: 1.0*(k-4)
    else if k > 12: 1.0*(k-12)
    else if builtin::int_mod i 2 == 0: 0.0
    else: -0.0
quantiles ps xs
quantiles [1.0,0.25,0.0,0.5,0.75,0.25,0.125,0.875] xs
quantiles [0.75,0.25] xs
iqr xs
(quantile 0.75 xs) - (quantile 0.25 xs)
quantiles [0.75,0.25,0.25] [7.0,2.0,9.0,3.0,1.0]"#,
    );
    assert_eq!(values.len(), 7);
    assert_eq!(values[0], "[]");
    assert_eq!(
        values[1],
        "[3.0, -0.0, -4.0, 0.0, 1.0, -0.0, 0.0, 2.0, 0.0]"
    );
    assert_eq!(values[2], "[3.0, -0.0, -4.0, 0.0, 1.0, -0.0, 0.0, 2.0]");
    assert_eq!(values[3], "[1.0, -0.0]");
    assert_eq!(values[4], values[5]);
    assert_eq!(values[6], "[7.0, 2.0, 2.0]");
}

#[test]
fn adjacent_ranks_share_only_their_stable_subintervals() {
    let values = roots(
        r#"use std::stats::*
my xs = (0..<65537).map: \i ->
    my k = builtin::int_mod (i*i*13+19*i) 17
    if k > 3 and k < 13:
        if builtin::int_mod i 2 == 0: 0.0 else: -0.0
    else: 1.0*(k-8)
my ps = [1.0,0.25,0.0,0.5,0.75,0.25,0.125,0.875,0.5,0.375,0.625,0.0625]
quantiles ps xs
quantiles [0.5,0.0,1.0,0.5] xs
quantiles [0.5,0.0,1.0,0.5] [7.0,0.0,-0.0,5.0,-8.0]"#,
    );
    assert_eq!(values.len(), 3);
    assert_eq!(
        values[0],
        "[7.0, 0.0, -8.0, -0.0, 5.0, 0.0, -0.0, 6.0, -0.0, -0.0, 0.0, -8.0]"
    );
    assert_eq!(values[1], "[-0.0, -8.0, 7.0, -0.0]");
    assert_eq!(values[2], values[1]);
}

#[test]
fn many_quantiles_preserve_signed_ties_and_cross_partition_interpolation() {
    let values = roots(
        r#"use std::stats::*
my xs = (0..<4101).map: \i ->
    my k = builtin::int_mod (i*83+11) 41
    if k > 13 and k < 24:
        if builtin::int_mod i 2 == 0: 0.0 else: -0.0
    else: 1.0*(k-19)
my ps = [1.0,0.875,0.286,0.1,0.0,0.125,0.5,0.5,0.375,0.625,
         0.648,0.84,0.7,0.6,0.125,0.0,1.0,0.91,0.9,0.96,0.1,0.625,0.94,0.611]
quantiles ps xs
quantiles ps (sorted xs)"#,
    );
    assert_eq!(values.len(), 2);
    assert_eq!(values[0], values[1]);
}

#[test]
fn single_quantiles_retain_stable_zeros_neighbours_and_extreme_values() {
    let values = roots(
        r#"use std::stats::*
my ps = [0.0,0.125,0.25,0.5,0.75,1.0]
my single xs = ps.map: \p -> quantile p xs
my zeros = (0..<4097).map: \i ->
    my k = builtin::int_mod (i*i*13+19*i) 17
    if k < 4: 1.0*(k-4)
    else if k > 12: 1.0*(k-12)
    else if builtin::int_mod i 2 == 0: 0.0
    else: -0.0
single zeros
quantiles ps zeros
my peak = (0..<4096).map: \i -> (if i < 2048: i else: 4095-i)*0.5
single peak
quantiles ps peak
my extremes = (0..<4096).map: \i -> if builtin::int_mod i 2 == 0: -1.0e308 else: 1.0e308
median extremes
(zeros[0],zeros[4096],peak[2048],extremes[4] < 0.0)"#,
    );
    assert_eq!(values.len(), 6);
    assert_eq!(values[0], "[-4.0, -0.0, 0.0, 0.0, 1.0, 3.0]");
    assert_eq!(values[0], values[1]);
    assert_eq!(values[2], values[3]);
    assert_eq!(values[4], "0.0");
    assert_eq!(values[5], "(-4.0, 0.0, 1023.5, true)");
}

#[test]
fn stable_merges_preserve_ties_across_complete_and_partial_runs() {
    let mut source = String::from("use std::stats::*\n");
    let mut expected = Vec::new();
    for n in [0_usize, 1, 2, 3, 5, 8, 9, 15, 16, 17, 31, 32, 33, 65, 97] {
        let values: Vec<f64> = (0..n).map(|i| ((n - i) * 13 % 7) as f64 - 3.0).collect();
        let mut ids: Vec<_> = (0..n).collect();
        ids.sort_by(|&i, &j| values[i].total_cmp(&values[j]));
        source.push_str(&format!(
            "my v{n}:array float = {values:?}\norder v{n}\nv{n}\n"
        ));
        expected.extend([format!("{ids:?}"), format!("{values:?}")]);
    }
    assert_eq!(roots(&source), expected);
}

#[test]
fn stable_prefixes_and_ranks_keep_each_original_position() {
    let mut source = String::from("use std::stats::*\n");
    let mut expected = Vec::new();
    let mut cases = vec![
        vec![],
        vec![3.0],
        vec![0.0, -0.0, 0.0, -0.0],
        vec![-2.0, -2.0, 0.0, -0.0, 1.0, 2.0, 2.0],
        vec![1.0, 5.0, 3.0, 2.0, 1.0],
        // Descending runs, including a plateau before the first drop,
        // partial final ties, signed zero and a late turn.
        vec![2.0, 1.0],
        vec![11.0, 8.0, 7.0, 3.0, 0.0, -1.0],
        vec![9.0, 9.0, 8.0, 6.0, 6.0, 6.0, 3.0, 3.0],
        vec![9.0, 5.0, 0.0, -0.0, -0.0, -2.0, -2.0],
        vec![9.0, 4.0, 4.0, 3.0, 1.0, 2.0],
        vec![8.0, 4.0, 0.0, 3.0, 3.0, -2.0],
        // One inversion. Check each end, both left and right
        // exhaustion, and ties that span the two runs.
        vec![4.0, -1.0, 1.0, 2.0, 3.0, 4.0, 6.0],
        vec![0.0, 1.0, 2.0, 3.0, 4.0, 4.0, 0.0],
        vec![0.0, 3.0, 5.0, 6.0, 0.0, 1.0, 3.0, 5.0, 6.0],
        vec![2.0, 2.0, 4.0, -1.0, 0.0, 0.0],
        // The ends pass, but the suffix has an interior inversion.
        vec![1.0, 2.0, 0.0, 2.0, 3.0, 1.0, 4.0, 5.0],
        // Two decreasing runs with equal keys across the turn.
        vec![5.0, 4.0, 2.0, 1.0, 5.0, 4.0, 2.0, 1.0],
        vec![9.0, 5.0, 4.0, 2.0, 4.0],
        vec![7.0, 3.0, 6.0, 3.0, 2.0, 0.0],
        // A plateau in the reversed prefix and an unsorted tail.
        vec![5.0, 5.0, 4.0, 1.0, -0.0, 0.0, 2.0, 1.0, 2.0],
        vec![5.0, 3.0, 2.0, 1.0, 4.0, 2.0, 2.0, 1.0],
        vec![7.0, 4.0, 6.0, 4.0, 1.0, 2.0, 0.0],
    ];
    for split in [1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33] {
        let mut xs: Vec<_> = (0..split).map(|i| (i / 3) as f64).collect();
        xs.extend([-1.0, 3.0, 0.0, 2.0, 3.0]);
        cases.push(xs);
    }
    for (k, xs) in cases.iter().enumerate() {
        let mut ids: Vec<_> = (0..xs.len()).collect();
        ids.sort_by(|&i, &j| xs[i].partial_cmp(&xs[j]).unwrap());
        let ranks: Vec<_> = xs
            .iter()
            .map(|x| {
                let less = xs.iter().filter(|&y| y < x).count();
                let equal = xs.iter().filter(|&y| y == x).count();
                less as f64 + (equal + 1) as f64 / 2.0
            })
            .collect();
        source.push_str(&format!(
            "my v{k}:array float = {xs:?}\norder v{k}\nrank v{k}\nv{k}\n"
        ));
        expected.extend([format!("{ids:?}"), format!("{ranks:?}"), format!("{xs:?}")]);
    }
    assert_eq!(roots(&source), expected);
}

#[test]
fn binary64_compensation_centering_and_scaling() {
    close(
        r#"use std::stats::*
my x = [1.0e16,1.0000000000000002e16]
sum [1.0e16,1,-1.0e16]
variance x
pvariance x
weighted_pvariance [1,1] x
mean [1.0e308,1.0e308]
psd [-1.0e308,1.0e308]
covariance [-1.0e308,1.0e308] [-0.1,0.1]
median [-1.0e308,1.0e308]
weighted_mean [1.0e308,1.0e308] [3,5]"#,
        &[1., 2., 1., 1., 1e308, 1e308, 2e307, 0., 4.],
    );
}

#[test]
fn scaled_moments_keep_the_rounded_sum_of_squares() {
    // Symmetric around zero, with a maximum of 257. Division rounds
    // before squaring, even in the middle of a full packed block.
    let results = roots(
        r#"use std::stats::*
my xs = (0..<515).map: \i -> 1.0*i-257.0
my zs = xs.map: \x -> x/257.0
my ss = sum: zs.map: \z -> z*z
pvariance xs
257.0*(257.0*(ss/515))
variance xs
257.0*(257.0*(ss/514))
pcovariance xs xs
pvariance [3.0,3.0,3.0]
covariance [1.0,2.0,3.0] [3.0,3.0,3.0]"#,
    );
    assert_eq!(results.len(), 7);
    assert_eq!(results[0], results[1]);
    assert_eq!(results[2], results[3]);
    assert_eq!(results[4], results[1]);
    assert_eq!(&results[5..], ["0.0", "0.0"]);
}

#[test]
fn missing_columns_stay_aligned_including_final_empty_fields() {
    let source = r#"use std::stats::*
use std::stats::table::*
my t = delimited "\t" "x\ty\r\n0\t4\nNA\t6\n1\t\n-.25\t+1.2e2"
my a = numeric_column "x" t
my b = numeric_column "y" t
my pairs = complete_pairs a.present b.present a.values b.values
complete_cases [a.present,b.present]
pairs.x
pairs.y
fill_missing 7 a.present a.values"#;
    assert_eq!(
        roots(source),
        [
            "[true, false, false, true]",
            "[0.0, -0.25]",
            "[4.0, 120.0]",
            "[0.0, 7.0, 1.0, -0.25]"
        ]
    );
}

#[test]
fn complete_pairs_preserve_array_snapshots_with_and_without_gaps() {
    let source = r#"use std::stats::*
my $a:array float = [8,7,6]
my $b:array float = [-5,-4,-3]
my yes = [true,true,true]
my all_rows = complete_pairs yes yes $a $b
my early = complete_pairs yes [true,true,false] $a $b
my later = complete_pairs [true,false,true] yes $a $b
&a[0] = 42.0
&b[2] = 91.0
say: (all_rows.x,all_rows.y)
say: (early.x,early.y)
say: (later.x,later.y)
say: ($a,$b)
my none = complete_pairs [] [] [] []
say: (none.x,none.y)"#;
    let mut out = Vec::new();
    execute(source, &mut out).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        concat!(
            "([8.0, 7.0, 6.0], [-5.0, -4.0, -3.0])\n",
            "([8.0, 7.0], [-5.0, -4.0])\n",
            "([8.0, 6.0], [-5.0, -3.0])\n",
            "([42.0, 7.0, 6.0], [-5.0, -4.0, 91.0])\n",
            "([], [])\n",
        )
    );
}

#[test]
fn streaming_groups_use_first_appearance_and_exact_keys() {
    let source = r#"use std::stats::group::*
my keys = ["", "a", "研", "", "研", "a"]
my xs = [1,2,3,4,5,6]
my f = moments_by keys xs
f.counts
f.means
(split_by keys xs).groups
my first = [1,2,3].fold empty_moments observe
my merged = merge_moments first: moments [4,5,6]
(finish_moments merged).variance
(finish_moments: [4,5,6].fold first observe).variance"#;
    assert_eq!(
        roots(source),
        [
            "[2, 2, 2]",
            "[2.5, 4.0, 4.0]",
            "[[1.0, 4.0], [2.0, 6.0], [3.0, 5.0]]",
            "opt::just 3.5",
            "opt::just 3.5",
        ]
    );
}

#[test]
fn rare_events_do_not_require_subtracting_the_lower_cdf_from_one() {
    close(
        r#"use std::stats::dist::*
snorm 0 1 9
st 1 1.0e160
qt(1,1.0e-160)
qnorm 0 1 0.975
qt 7 0.975
dbeta 1 4 0
qbinom 5 0.5 0.5
qgeom 0.5 0.75
qpois 0 0.95
dhyper 0 0 0 0"#,
        &[
            1.1285884059538324e-19,
            std::f64::consts::FRAC_1_PI * 1e-160,
            -std::f64::consts::FRAC_1_PI * 1e160,
            1.959963984540054,
            2.364624251592784,
            4.,
            2.,
            1.,
            0.,
            1.,
        ],
    );
}

#[test]
fn distribution_boundaries_and_zero_weight_rows_are_exact() {
    let source = r#"use std::stats::*
use std::stats::dist::*
use std::stats::robust::*
qbinom 1001 0.5 0.5
qbinom 100001 0.5 0.5
pbinom 1001 0.5 500
phyper 80 80 80 79
shyper 80 80 80 79 > 0.0
phyper 80 80 80 80
weighted_pvariance [0,1,1] [1.0e200,1,3]
weighted_pvariance [1,1,0] [1,3,1.0e200]
weighted_quantile 0.5 [1.0e308,1.0e308] [1,3]"#;
    assert_eq!(
        roots(source),
        [
            "500", "50000", "0.5", "1.0", "true", "1.0", "1.0", "1.0", "1.0"
        ]
    );
}

#[test]
fn tied_ranks_discrete_tests_and_adjustment() {
    close(
        r#"use std::stats::infer::*
use std::stats::adjust::*
(fisher_exact 1 9 11 3).p_value
(binomial_test 0.5 2 10).p_value
(mann_whitney [1,2,4,6,9] [3,4,4,7,6]).p_value
(benjamini_hochberg [0.01,0.2,0.03,0.02,0.01])[4]
(holm [0.01,0.2,0.03,0.02,0.01])[1]"#,
        &[
            0.0027594561852200836,
            0.109375,
            0.6713732405408726,
            0.025,
            0.2,
        ],
    );
}

#[test]
fn glm_iteration_limits_and_undefined_precision_are_visible() {
    let source = r#"use std::stats::model::*
use std::stats::metrics::*
my x = [[-1],[-1],[-1],[-1],[1],[1],[1],[1]]
my y = [0,1,0,0,1,1,0,1]
(logistic 30 x y).converged
(logistic 1 x y).converged
(logistic 10 x [0,0,0,0,1,1,1,1]).converged
(binary_report 0.5 [0,1] [0.1,0.2]).precision
roc_auc [1,0,1,0] [0.5,0.5,0.5,0.5]"#;
    assert_eq!(roots(source), ["true", "false", "false", "opt::nil", "0.5"]);
}

#[test]
fn fixed_seed_can_resume_across_odd_batches() {
    let source = r#"use std::stats::sample::*
my a = rnorm 42 3
my b = rnorm a.seed 4
my full = rnorm 42 7
my joined = a.values+b.values
my sizes = builtin::length joined == 7 and builtin::length full.values == 7
(0..<7).fold sizes (\ok i -> ok and joined[i] == full.values[i])
b.seed == full.seed
(runif 1 3).seed
(sample 42 3 [1,2,3,4,5]).values"#;
    assert_eq!(
        roots(source),
        ["true", "true", "1622650073", "[4.0, 3.0, 2.0]"]
    );
}

#[test]
fn csv_keeps_quoted_separators_line_breaks_and_escaped_quotes() {
    let source = r#"use std::stats::table::*
my bom = builtin::bytes_to_utf8_lossy [239,187,191]
my q = "\""
my first = q+" 研,究 "+q+",2\r\n"
my second = q+"一"+q+q+"二\r\n三"+q+","
my t = delimited ",": bom+"名,値\r\n"+first+second
my names = column "名" t
names[0] == " 研,究 "
names[1] == "一"+q+"二\r\n三"
(numeric_column "値" t).present
(numeric_column "b": delimited "\t" "a\tb\n\t\n1\t2").present"#;
    assert_eq!(
        roots(source),
        ["true", "true", "[true, false]", "[false, true]"]
    );
}

#[test]
fn repeated_row_indices_and_factor_levels_apply_to_new_observations() {
    let source = r#"use std::stats::*
use std::stats::group::*
use std::stats::sample::*
my levels = (factor ["B","A","C","A"]).levels
my keys = ["A","B","C"]
my rows = treatment levels keys
select [true,false,true] keys
gather [2,0,2] rows
one_hot levels ["C","B"]
(fold_ids 1729 3 10).values"#;
    assert_eq!(
        roots(source),
        [
            r#"["A", "C"]"#,
            "[[0.0, 1.0], [1.0, 0.0], [0.0, 1.0]]",
            "[[0.0, 0.0, 1.0], [1.0, 0.0, 0.0]]",
            "[2, 1, 0, 2, 0, 1, 2, 0, 0, 1]"
        ]
    );
}

#[test]
fn small_sample_tests_count_ties_and_extreme_allocations() {
    close(
        r#"use std::stats::exact::*
my signed = signed_rank_exact [1,2,4,-1,5,0] [0,0,0,0,0,0]
signed.statistic
signed.p_value
(signed_rank_exact [1] [1]).p_value
(mann_whitney_exact [1,2,3,4] [5,6,7]).p_value
(ks_two_sample [1,2,3,4] [5,6,7]).p_value
(ks_two_sample [1,2,4,8] [3,5,6,7]).p_value"#,
        &[1.5, 6.0 / 32.0, 1.0, 2.0 / 35.0, 2.0 / 35.0, 54.0 / 70.0],
    );
}

#[test]
fn pointwise_intervals_use_training_coordinates_and_future_variance() {
    close(
        r#"use std::stats::model::*
use std::stats::report::*
my fit = lm [[1],[2],[3],[4]] [2,4,5,9]
my at = [[5]]
my m = mean_interval 0.95 fit at
my p = prediction_interval 0.95 fit at
m.estimate[0]
m.stderr[0]
p.stderr[0]
(vcov fit)[0][1]
(lm_summary fit).r_squared
(lm_table 0.95 fit).p_value[1]"#,
        &[
            10.5,
            1.35_f64.sqrt(),
            1.5,
            -0.45,
            1.0 - 1.8 / 26.0,
            0.035236178762268,
        ],
    );
}

#[test]
fn correlation_limits_and_nonparametric_blocks() {
    close(
        r#"use std::stats::infer::*
my ci = pearson_interval 0.95 [1,2,4,6,9] [3,4,4,7,6]
ci.lower
ci.upper
(friedman [[1,2,3],[3,2,3],[4,3,1],[0,4,5]]).statistic"#,
        &[-0.21080797727075754, 0.988066660515404, 14.0 / 15.0],
    );
}

#[test]
fn rejects_invalid_inputs_before_recycling_or_dropping_observations() {
    for (module, call, reason) in [
        ("", "mean []", "empty sample"),
        ("", "sd [1]", "insufficient observations"),
        ("", "pearson [1,2] [4]", "unequal column lengths"),
        ("", "pearson [1,1] [2,3]", "constant sample"),
        ("", "quantile 1.1 [1,2]", "probability outside"),
        ("", "quantile 1.1 []", "empty sample"),
        ("", "quantiles [] [0.0/0.0]", "expected finite"),
        ("", "quantiles [1.5] []", "empty sample"),
        ("", "iqr []", "empty sample"),
        ("", "quantiles [0.5,1.5] [1,2]", "probability outside"),
        (
            "",
            r#"quantile 1.1: (0..<4096).map: \i -> if i == 1789: 0.0/0.0 else: 1.0*(builtin::int_mod i 17)"#,
            "expected finite",
        ),
        ("", "weighted_mean [1,-1] [1,2]", "negative weight"),
        ("", "sorted [0.0/0.0]", "expected finite"),
        ("", "order [0,1,1.0/0.0]", "expected finite"),
        ("", "rank [0,0.0/0.0,0]", "expected finite"),
        ("::dist", "pnorm 0 0 1", "positive parameter"),
        ("::dist", "qt 4 1", "quantile needs"),
        (
            "::table",
            r#"required_column "a": delimited "," "a,b\nNA,1""#,
            "missing value in a",
        ),
        (
            "::table",
            r#"numeric_column "a": delimited "," "a,b\n1e,2""#,
            "invalid number in a at row 1",
        ),
        ("::table", r#"delimited "," "a,b\n1,2,3""#, "ragged table"),
        (
            "::model",
            "lm [[1,2],[2,4],[3,6],[4,8]] [1,2,3,4]",
            "rank deficient",
        ),
        ("::sample", "sample 1 3 [1,2]", "larger than population"),
        ("::sample", "fold_ids 7 4 3", "folds"),
        ("::series", "pacf 3 [1,2,3]", "lag outside sample"),
        (
            "::forecast",
            "ljung_box 2 2 [1,2,3,4]",
            "invalid test degrees",
        ),
        (
            "::group",
            r#"treatment ["a","b"] ["c"]"#,
            "unknown factor level",
        ),
        (
            "::table",
            r#"delimited "," ("a,b\n1,"+"\"")"#,
            "unterminated quoted field",
        ),
        (
            "::table",
            r#"delimited "," ("a,b\n"+"\""+"x"+"\""+"z,3")"#,
            "after quote",
        ),
        ("::exact", "ks_two_sample [1,2] [2,4]", "distinct values"),
        ("", "gather [2] [1,2]", "row index out of bounds"),
    ] {
        let source = format!("use std::stats{module}::*\n{call}");
        let result = execute(&source, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

#[test]
fn example_programs_need_no_native_statistics_provider() {
    for (source, expected) in [
        (
            include_str!("../../../examples/stats/overview.yu"),
            "10.125",
        ),
        (
            include_str!("../../../examples/stats/bootstrap.yu"),
            "lower: 5.0, upper: 10.5",
        ),
        (
            include_str!("../../../examples/stats/survival.yu"),
            "just 5.0",
        ),
        (
            include_str!("../../../examples/stats/cross_validation.yu"),
            "(12, 0.82895",
        ),
        (
            include_str!("../../../examples/stats/time_series.yu"),
            "df: 3, p_value: 0.54006",
        ),
        (
            include_str!("../../../examples/stats/small_samples.yu"),
            "p_value: 0.125, statistic: 0.0",
        ),
        (
            include_str!("../../../examples/stats/multivariate.yu"),
            "[0, 1, 0, 0, 0]",
        ),
    ] {
        let mut out = Vec::new();
        execute(source, &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        assert!(text.contains(expected), "{text}");
    }
}

#[test]
fn native_numeric_wrappers_keep_zero_nonfinite_values_and_diagnostics() {
    for (expr, message) in [
        ("root (-1.0)", "stats: negative square root"),
        ("ln (-1.0)", "stats: negative logarithm argument"),
        ("ln (-1.0/0.0)", "stats: negative logarithm argument"),
        ("root (-1.0/0.0)", "stats: negative square root"),
    ] {
        let src = format!("use std::stats::numeric::*\n{expr}");
        assert!(
            matches!(execute(&src, &mut Vec::new()), Err(RunError::Abort(s)) if s.as_ref() == message)
        );
    }
    let values = roots(
        r#"use std::stats::numeric::*
my infinity = 1.0/0.0
my nan = 0.0/0.0
(root (-0.0), ln (-0.0), ln 0.0)
(root infinity, ln infinity, exponential infinity, exponential (-infinity))
(root nan, ln nan, exponential nan)
(exponential 709.782712893384 < infinity, exponential 710.0)
(exponential (-745.1332191019411) > 0.0, exponential (-746.0))
(log1p 0.0,expm1 0.0,sigmoid 0.0)"#,
    );
    assert_eq!(
        values,
        [
            "(-0.0, -inf, -inf)",
            "(inf, inf, inf, 0.0)",
            "(NaN, NaN, NaN)",
            "(true, inf)",
            "(true, 0.0)",
            "(0.0, 0.0, 0.5)"
        ]
    );
}
