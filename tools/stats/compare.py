"""Compare the Yulang CLI with Python and R using deterministic inputs.

Run from the repository root with a release CLI. The basic checks require
NumPy and SciPy. Options add pandas, scikit-learn, statsmodels, arviz-stats, linearmodels, Rscript and distribution grids.
"""

import argparse
import ast
import subprocess
from pathlib import Path

import numpy as np
from check_anova import fixed_effects, repeated, statsmodels_anova
from check_arima import conditional_arima
from check_bayes import conjugate, vectors
from check_bayes_lm import conjugate_regression
from check_categorical import (
    categorical_models,
    r_categories,
    sklearn_categories,
    statsmodels_categories,
)
from check_causal import statsmodels_treatment, treatment_contrasts
from check_classification import classifiers, curves, iris
from check_clusters import cluster_scores, distances, hierarchy
from check_columns import randomized, resampling, summaries
from check_comparisons import r_tukey, range_distribution, simultaneous_means
from check_concentrated import concentrated_quantiles, integrated
from check_count_fitting import count_fits, precise_count_fits, r_count_fits
from check_covariance import correlations, hotelling, shrinkage
from check_cox import cox_lung, cox_r, matrices, phreg
from check_dataframe import verify as verify_dataframe
from check_design import design_matrices, r_design
from check_discriminant import discriminants, mass_iris, regularized_discriminants
from check_distributions import (
    boundaries,
    discrete_grid,
    distribution_grid,
    distributions,
    frozen_laws,
    normal_grid,
    special_functions,
)
from check_effects import comparisons, effects, intervals
from check_features import features, grouped
from check_fitting import continuous_fits, precise_fits, r_fits
from check_glm import (
    glm_checks,
    profiled_counts,
    r_glm,
    r_profiled_counts,
    statsmodels_glm,
    statsmodels_profiled_counts,
)
from check_gof import empirical, ks_grid
from check_inference import dispersion_and_signs, exact_tests, inference, survival
from check_integration import numerical_integration, r_quadrature
from check_iv import instrument_models, linearmodels_iv
from check_kalman import state_estimates
from check_laws import additional_grid, additional_laws
from check_mcmc import arviz_diagnostics, posterior_chains
from check_mixed import mixed_models
from check_model_data import frame_matrices, r_model_frame
from check_model_tests import break_tests, statsmodels_model_tests
from check_models import air_quality, clustering, models, poisson, reports, time_series
from check_nonlinear import nonlinear_models, r_nonlinear
from check_normality import log_gaussian, normality, normality_grid
from check_optimize import bfgs_checks, derivative_checks, r_optimizer
from check_origin import r_origin, regression_origin
from check_pairs import masked_pairs, pandas_pairs, r_pairs
from check_panel import linearmodels_panel, panel_indicators, statsmodels_panel
from check_plot_data import distribution_graphics, r_bandwidth
from check_power import noncentral, noncentral_grid, planning
from check_prediction import conformal, inspection, regression_pipeline
from check_preparation import imputation, partitions, tables
from check_random_coefficients import (
    r_random_pairs,
    random_pair_checks,
    statsmodels_random_pairs,
)
from check_refit import refitting
from check_regression import diagnostics, penalties
from check_resampling import (
    boot_intervals,
    confidence,
    exact_allocations,
    sampling_designs,
)
from check_responses import (
    discrete_frames,
    label_frames,
    r_csv_responses,
    r_discrete_frames,
)
from check_robust_regression import (
    r_robust_regression,
    robust_models,
    sklearn_quantiles,
    statsmodels_robust,
)
from check_splines import column_bases, r_splines
from check_stationarity import statsmodels_unit_roots, unit_root_checks
from check_survival import concordance_pairs, right_censoring
from check_vectors import vector_draws, vector_laws
from check_weights import exact_weights, r_weights, weighted_samples
from check_windows import scales, smoothing, windows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path, help="save generated inputs for Wasm or JIT replay")
    parser.add_argument("--r", action="store_true", help="Also compare with Rscript")
    parser.add_argument(
        "--r-packages",
        action="store_true",
        help="Include R with boot, MASS, nnet, nortest, nlme and survival",
    )
    parser.add_argument(
        "--grid",
        action="store_true",
        help="Check a wider range of continuous and discrete distribution parameters",
    )
    parser.add_argument(
        "--mpmath",
        action="store_true",
        help="Use high-precision quadrature and likelihood references",
    )
    parser.add_argument("--linearmodels", action="store_true", help="Check IV with linearmodels")
    parser.add_argument("--arviz", action="store_true", help="Check diagnostics with arviz-stats")
    parser.add_argument("--statsmodels", action="store_true", help="Also compare with statsmodels")
    parser.add_argument(
        "--sklearn", action="store_true", help="Also compare with pandas and scikit-learn"
    )
    args = parser.parse_args()
    if args.r_packages:
        args.r = True
    suite = Suite(args.binary.resolve(), args.write_yu)
    summaries(suite)
    design_matrices(suite)
    suite.count += verify_dataframe(suite.binary, args.write_yu)
    frame_matrices(suite)
    discrete_frames(suite)
    label_frames(suite)
    robust_models(suite)
    nonlinear_models(suite)
    numerical_integration(suite)
    range_distribution(suite)
    simultaneous_means(suite)
    fixed_effects(suite)
    mixed_models(suite, args.r_packages, args.statsmodels)
    state_estimates(suite, args.r, args.statsmodels)
    conditional_arima(suite, args.r)
    posterior_chains(suite)
    conjugate_regression(suite)
    treatment_contrasts(suite)
    instrument_models(suite)
    distribution_graphics(suite)
    column_bases(suite)
    regression_origin(suite)
    unit_root_checks(suite)
    break_tests(suite)
    derivative_checks(suite)
    panel_indicators(suite)
    categorical_models(suite)
    random_pair_checks(suite)
    bfgs_checks(suite)
    if args.r:
        r_bandwidth(suite)
        r_splines(suite)
        r_optimizer(suite)
        r_origin(suite)
    if args.linearmodels:
        linearmodels_iv(suite)
        linearmodels_panel(suite)
    if args.arviz:
        arviz_diagnostics(suite)
    repeated(suite, args.r)
    glm_checks(suite)
    profiled_counts(suite)
    partitions(suite)
    conformal(suite)
    if args.sklearn:
        pandas_pairs(suite)
        tables(suite)
        features(suite)
        regression_pipeline(suite)
        inspection(suite)
        grouped(suite)
        windows(suite)
        imputation(suite)
        penalties(suite)
        curves(suite)
        classifiers(suite)
        sklearn_categories(suite)
        sklearn_quantiles(suite)
        discriminants(suite)
        cluster_scores(suite)
        shrinkage(suite)
        if args.r:
            iris(suite)
    distributions(suite, args.r)
    frozen_laws(suite)
    additional_laws(suite)
    noncentral(suite)
    planning(suite, args.r, args.statsmodels)
    conjugate(suite, args.r)
    vectors(suite)
    vector_draws(suite)
    vector_laws(suite)
    inference(suite, args.r)
    continuous_fits(suite)
    count_fits(suite)
    refitting(suite)
    empirical(suite, args.r)
    log_gaussian(suite)
    special_functions(suite)
    normality(suite, args.r, args.r_packages)
    comparisons(suite, args.r, args.statsmodels)
    effects(suite, args.r, args.statsmodels)
    intervals(suite, args.r, args.statsmodels)
    exact_tests(suite)
    models(suite, args.r)
    matrices(suite)
    regularized_discriminants(suite)
    weighted_samples(suite)
    masked_pairs(suite)
    correlations(suite)
    if args.statsmodels:
        phreg(suite)
        statsmodels_glm(suite)
        statsmodels_profiled_counts(suite)
        statsmodels_treatment(suite)
        statsmodels_anova(suite)
        statsmodels_unit_roots(suite)
        statsmodels_model_tests(suite)
        statsmodels_panel(suite)
        statsmodels_categories(suite)
        statsmodels_robust(suite)
        statsmodels_random_pairs(suite)
        hotelling(suite)
    diagnostics(suite, args.r, args.statsmodels)
    reports(suite, args.r)
    resampling(suite)
    confidence(suite)
    sampling_designs(suite)
    exact_allocations(suite)
    randomized(suite)
    dispersion_and_signs(suite)
    poisson(suite, args.r)
    clustering(suite)
    distances(suite)
    hierarchy(suite, args.r)
    survival(suite)
    concordance_pairs(suite)
    boundaries(suite)
    time_series(suite, args.r, args.statsmodels)
    scales(suite)
    if args.r:
        r_design(suite)
        r_weights(suite)
        r_pairs(suite)
        r_model_frame(suite)
        r_discrete_frames(suite)
        r_csv_responses(suite)
        r_nonlinear(suite)
        r_quadrature(suite)
        r_tukey(suite)
        r_glm(suite, args.r_packages)
        air_quality(suite)
        smoothing(suite)
    if args.r_packages:
        r_fits(suite)
        r_count_fits(suite)
        r_random_pairs(suite)
        r_categories(suite)
        r_robust_regression(suite)
        r_profiled_counts(suite)
        boot_intervals(suite)
        mass_iris(suite)
        right_censoring(suite)
        cox_r(suite)
        cox_lung(suite)
    if args.mpmath:
        precise_fits(suite)
        precise_count_fits(suite)
        integrated(suite)
    if args.grid:
        concentrated_quantiles(suite)
        exact_weights(suite)
        distribution_grid(suite)
        normal_grid(suite)
        normality_grid(suite, args.r, args.r_packages)
        discrete_grid(suite)
        additional_grid(suite)
        noncentral_grid(suite)
        ks_grid(suite)
    print(
        f"{suite.count} comparisons passed (R: {args.r}, R packages: {args.r_packages}, sklearn: {args.sklearn}, statsmodels: {args.statsmodels}, grid: {args.grid}, mpmath: {args.mpmath}, ArviZ: {args.arviz}, linearmodels: {args.linearmodels})"
    )


class Suite:
    def __init__(self, binary, write_yu=None):
        self.binary = binary
        self.count = 0
        self.write_yu = write_yu
        if write_yu is not None:
            write_yu.mkdir(parents=True, exist_ok=True)

    def run(self, modules, setup, cases, *, atol=2e-12, rtol=2e-10):
        imports = "".join(f"use std::stats{path}::*\n" for path in modules)
        program = imports + setup + "\n" + "".join(f"say: {expr}\n" for expr, _ in cases)
        if self.write_yu is not None:
            path = self.write_yu / f"stats_compare_{self.count:06}.yu"
            path.write_text(program, encoding="utf-8")
        result = subprocess.run(
            [self.binary, "run"],
            input=program,
            text=True,
            capture_output=True,
            check=False,
            timeout=90,
        )
        if result.returncode:
            raise RuntimeError(f"{result.stderr}\n{program[:1400]}")
        lines = result.stdout.splitlines()
        if len(lines) != len(cases):
            raise AssertionError(f"expected {len(cases)} outputs, received {len(lines)}")
        for line, (expr, expected) in zip(lines, cases):
            value = ast.literal_eval(line)
            if np.shape(value) != np.shape(expected):
                raise AssertionError(
                    f"{expr} returned shape {np.shape(value)}, expected {np.shape(expected)}"
                )
            np.testing.assert_allclose(
                value,
                expected,
                rtol=rtol,
                atol=atol,
                equal_nan=False,
                err_msg=f"{expr} in {modules}",
            )
            self.count += 1

    @staticmethod
    def r_values(exprs):
        script = "cat(sprintf('%.17g', c(" + ",".join(exprs) + ")),sep='\\n')"
        out = subprocess.check_output(["Rscript", "--vanilla", "-e", script], text=True, timeout=30)
        return [float(x) for x in out.splitlines()]


if __name__ == "__main__":
    main()
