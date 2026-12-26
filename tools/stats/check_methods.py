"""Exercise every statistics default method against its functional API."""

import argparse
import re
import subprocess
from pathlib import Path

METHODS = Path("lib/std/stats/methods.yu")

DATA = r"""
my x = [3.0,1.0,6.0,4.0,8.0,2.0]
my y = [1.5,5.5,9.5,2.5,3.5,4.5]
my g = ["A","A","B","A","B","C"]
my indicators = [true,true,false,true,false,true]
my raw = [["x","y"],["1","3"],["2","4"]]
my rows = [[1.0],[2.0],[3.0],[4.0],[5.0],[6.0]]
my groups = [x,y]
my cells = [[7.0,3.0,4.0],[4.0,6.0,5.0],[4.0,7.0,1.0]]
my probs = [0.04,0.01,0.05,0.3,0.1,0.8]
my binary = [0.0,0.0,1.0,0.0,1.0,1.0]
my initial = [[1.0],[6.0]]
"""
MODELS = """
my fit = lm rows y
my logit = logistic 50 rows binary
my counts_fit = poisson_fit 50 rows [1,1,3,4,2,5]
my km = kmeans 10 initial rows
my principal = pca rows
my scaler = standardizer rows
my ar = ar_fit 1 x
my survival = kaplan_meier x indicators
my test = welch_t x y
"""


def cases():
    checks = [
        ("nobs", "x.nobs", "builtin::length x"),
        ("observation", "x.observation 2", "x[2]"),
        ("nobs", "[8,6].nobs", "2"),
        ("observation", "[8,6].observation 1", "6.0"),
    ]

    def compare(receiver, names, before="", after="", *, apply=""):
        for name in names.split():
            method = f"{receiver}.{name} {before} {after}".strip()
            function = f"{name} {before} {receiver} {after}".strip()
            suffix = apply if apply.startswith(".") else f" {apply}"
            checks.append((name, f"({method}){suffix}", f"({function}){suffix}"))

    compare(
        "x",
        """observations stream_summary describe sum mean median minimum maximum
            span center variance pvariance sd psd sem zscore skewness kurtosis geometric_mean
            harmonic_mean rms order sorted iqr mad rank frequencies modes robust_scale gini
            entropy moments""",
    )
    compare("x", "weighted_mean weighted_pvariance", "y")
    compare("x", "weighted_quantile", "0.6 y")
    compare("x", "trimmed_mean", "0.2")
    compare(
        "x",
        "covariance pcovariance pearson spearman kendall theil_sen kl_divergence",
        after="y",
    )
    compare("x", "quantile", "0.35")
    compare("x", "quantiles", "[0.25,0.9]")
    compare("x", "ecdf", apply="2.0")
    compare("x", "histogram", "[0.0,4.0,8.0]")
    compare("x", "winsorize", "0.1 0.9")
    compare("x", "tukey_outliers", "1.5")
    compare("x", "kde", "0.7", apply="2.5")
    compare("x", "moments_by split_by", "g")
    compare("x", "summarize_by", "mean g")
    compare("x", "select", "indicators")
    compare("g", "gather", "[2,1,2]")
    compare("raw", "column numeric_column required_column", '"y"')
    compare("g", "factor counts")
    compare("g", "crosstab", after='["t","f","f","t","t","t"]')
    compare("g", "one_hot treatment", '["B","A","C"]')
    compare("cells", "transpose column_means covariance_matrix correlation_matrix")
    compare(
        "x",
        "diff pct_change rolling_sum rolling_mean rolling_sd rolling_median acf pacf lag_matrix",
        "2",
    )
    compare("x", "cumsum cumprod cummin cummax durbin_watson")
    compare("x", "rolling", "3 mean")
    compare("x", "ccf", "2", "y")
    compare("x", "ewma", "0.3")
    compare("x", "ar_fit", "1")
    compare("x", "seasonal_naive", "2 4")
    compare("x", "ljung_box box_pierce", "2 1")
    compare("x", "sample resample", "42 3")
    compare("x", "shuffle", "42")
    compare("x", "bootstrap", "42 7 mean")
    compare("x", "percentile_interval", "0.9")
    compare("x", "basic_interval", "0.9 4.0")
    compare("x", "jackknife", "mean")
    compare("x", "t_test", "0.5")
    compare(
        "x",
        """paired_t welch_t pooled_t cohens_d pearson_test spearman_test variance_test
            mann_whitney mann_whitney_exact signed_rank signed_rank_exact ks_two_sample sign_test""",
        after="y",
    )
    compare("x", "pearson_interval", "0.95", "y")
    compare("x", "goodness_of_fit", after="[4.0,4.0,4.0,4.0,4.0,4.0]")
    compare("groups", "anova welch_anova kruskal_wallis levene bartlett")
    compare("cells", "chi_square friedman")
    compare("x", "jarque_bera")
    compare("probs", "bonferroni holm hochberg benjamini_hochberg benjamini_yekutieli")
    compare("x", "kaplan_meier", after="indicators")
    compare("x", "linear_fit", after="y")
    compare("rows", "lm", after="y")
    compare("rows", "weighted_lm", "x", "y")
    compare("rows", "logistic", "50", "binary")
    compare("rows", "poisson_fit", "50", "[1,1,3,4,2,5]")
    compare("rows", "standardizer pca")
    compare("rows", "kmeans", "10 initial")
    compare("x", "mse rmse mae mape median_absolute_error r_squared", after="y")
    compare("binary", "confusion binary_report", "0.3", "probs")
    compare("binary", "brier_score log_loss roc_auc average_precision", after="probs")

    split = len(checks)
    compare("test", "t_interval", "0.9")
    compare("fit", "predict", after="rows")
    compare("fit", "lm_summary vcov")
    compare("fit", "lm_table", "0.9")
    compare("fit", "mean_interval prediction_interval", "0.9", "rows")
    compare("logit", "glm_table", "0.9")
    compare("logit", "predict_probability", after="rows")
    compare("counts_fit", "predict_count", after="rows")
    compare("principal", "project_pca", after="rows")
    compare("scaler", "standardize", after="rows")
    checks.append(("cluster_labels", "km.cluster_labels rows", "cluster_labels km.centers rows"))
    compare("ar", "forecast_ar", "4")
    compare("survival", "median_survival")
    compare("survival", "survival_at", after="3.0")
    batches = [(DATA, checks[:split]), (DATA + MODELS, checks[split:])]
    checks = []
    setup = (
        DATA
        + """
my table = [["id","n"],["A","1"],["B",""],["B","3"]]
my lookup = [["id","label"],["B","blue"],["C","tan"]]
my long = pivot_longer ["x"] "name" "value" raw
my column_n = numeric_column "n" table
my model = fit_imputer median ["n"] table
my folds = [0,1,2,0,1,2]
my train_model a b c = predict(lm a b,c)
"""
    )
    compare("raw", "data_rows")
    compare("raw", "select_columns", '["y","x"]')
    compare("raw", "rename_column", '"x" "z"')
    compare("raw", "with_column", '"z" ["3","5"]')
    compare("table", "filter_rows", "[false,true,false]")
    compare("table", "take_rows", "[2,0]")
    compare("raw", "sort_rows", '"y"')
    compare("table", "drop_missing", '["n"]')
    compare("table", "distinct_rows", '["id"]')
    compare("raw", "bind_rows", after="raw")
    compare("raw", "bind_columns", after="lookup")
    checks.append(
        ("format_delimited", 'raw.format_delimited(",").len', '(format_delimited "," raw).len')
    )
    compare("g", "match_keys", '["C","A"]')
    for name in ["inner_join", "left_join", "full_join", "semi_join", "anti_join"]:
        checks.append((name, f'table.{name} "id" lookup', f'{name} "id" table lookup'))
    compare("raw", "pivot_longer", '["x"] "name" "value"')
    compare("long", "pivot_wider", '"x" "name" "value"')
    compare("table", "complete_rows", '["n"]')
    compare("table", "fit_imputer", 'median ["n"]')
    compare("model", "impute_rows", after="table")
    compare(
        "column_n",
        "observed missing_count impute_mean impute_median forward_fill backward_fill interpolate_missing",
    )
    compare("column_n", "replace_missing", "7.0")
    compare("folds", "fold_indices", "1")
    compare("g", "stratified_folds group_folds", "17 3")
    compare("rows", "cross_predict", "folds train_model", "y")
    compare("rows", "cross_validate", "folds train_model rmse", "y")
    compare("x", "fold_scores", "folds rmse", "y")
    batches.append((setup, checks))

    checks = []
    compare("fit", "leverage leave_one_out influence studentized vif", after="rows")
    compare("fit", "linear_contrast", "0.95 0.0 [1.0,2.0]")
    compare("fit", "lm_information")
    compare("fit", "robust_vcov", '"HC3"', "rows")
    compare("fit", "cluster_vcov", "g", "rows")
    compare("fit", "hac_vcov", "2", "rows")
    compare("fit", "robust_table", '0.9 "HC1"', "rows")
    compare("fit", "cluster_table", "0.9 g", "rows")
    compare("fit", "covariance_table", "0.9 4", "(vcov fit)")
    batches.append((DATA + MODELS, checks))

    checks = []
    setup = (
        DATA
        + """
my alphas = [0.05,0.8,8.0]
my folds = [0,1,2,0,1,2]
"""
    )
    compare("rows", "ridge lasso", "0.5", "y")
    compare("rows", "elastic_net", "0.5 0.3", "y")
    compare("rows", "lasso_alpha_max", after="y")
    compare("rows", "ridge_cv lasso_cv", "alphas folds", "y")
    compare("rows", "elastic_net_cv", "0.5 alphas folds", "y")
    batches.append((setup, checks))

    checks = []
    setup = (
        DATA
        + """
my ordered = sorted x
my levels = ["A","B","C"]
my ps = [[0.1,0.2,0.7],[0.5,0.3,0.2],[0.2,0.6,0.2],[0.7,0.1,0.2],[0.1,0.4,0.5],[0.1,0.2,0.7]]
my labels = class_labels levels ps
my trained = gaussian_nb rows g
my test = [[1.5],[4.25]]
"""
    )
    compare("g", "label_codes", "levels")
    compare(
        "binary",
        "roc_curve precision_recall_curve threshold_counts youden_threshold",
        after="probs",
    )
    compare("ordered", "auc", after="x")
    compare("binary", "calibration_curve", "4", "probs")
    compare("binary", "fbeta_threshold", "1.0", "probs")
    compare("g", "confusion_matrix classification_report classification_accuracy", after="labels")
    compare("g", "top_k_accuracy", "2 levels", "ps")
    compare(
        "g",
        "multiclass_log_loss cross_entropy_logits multiclass_brier multiclass_roc_auc",
        "levels",
        "ps",
    )
    compare("x", "softmax log_softmax")
    compare("ps", "class_labels", "levels")
    compare("rows", "knn_classifier", "3", "g", apply=".predict test")
    compare("rows", "knn_regressor", "2", "y", apply=".predict test")
    compare("rows", "nearest_centroid gaussian_nb", after="g", apply=".predict test")
    compare("rows", "gaussian_nb_smoothing", "0.1", "g", apply=".predict test")
    compare("rows", "neighbor_indices", "2", "test")
    compare("trained", "class_levels")
    compare("trained", "decode_predictions", after="ps")
    batches.append((setup, checks))

    checks = []
    compare("x", "cohens_dz hedges_g cliffs_delta", after="y")
    compare("test", "tost", "(-3) 3")
    compare("x", "variance_interval", "0.95")
    compare("x", "variance_ratio_interval", "0.95", "y")
    compare("groups", "anova_effects pairwise_common_t pairwise_mann_whitney dunn_test")
    compare("groups", "pairwise", "welch_t")
    compare("cells", "cramers_v contingency_residuals")
    compare("probs", "sidak holm_sidak hommel")
    checks += [
        ("successes", "indicators.successes", "4"),
        ("trials", "indicators.trials", "6"),
        ("proportion_test", "indicators.proportion_test b", "proportion_test 4 6 7 10"),
        ("binomial_test", "b.binomial_test 0.6", "binomial_test 0.6 7 10"),
        ("binomial_interval", "indicators.binomial_interval 0.95", "binomial_interval 0.95 4 6"),
        ("wilson_interval", "indicators.wilson_interval 0.95", "wilson_interval 0.95 4 6"),
    ]
    for name in ("proportion_difference_interval", "odds_ratio_interval", "risk_ratio_interval"):
        checks.append((name, f"b.{name} 0.95 indicators", f"{name} 0.95 7 10 4 6"))
    batches.append((DATA + "\nmy b = counted_trials 7 10\nmy test = welch_t x y\n", checks))

    checks = []
    compare("g", "group_indices")
    compare("x", "group_by", "g", apply=".summary")
    compare("x", "transform_by", "rank g")
    compare("x", "broadcast_by", "median g")
    compare("x", "quantile_breaks", "3")
    compare("x", "bucketize bucketize_right", "[2,3,3,6]")
    compare("train", "normalize_rows")
    compare("train", "z_scaler minmax_scaler robust_scaler", apply=".transform test")
    compare("train", "fit_scaler", "mean psd", apply=".transform test")
    compare("train", "pca_transform polynomial_map interaction_map", "2", apply=".transform test")
    compare("train", "polynomial_features interaction_features", "2")
    compare("train", "fit_pipeline", "z_scaler (pca_transform 2)", apply=".transform test")
    compare("step", "transform inverse_transform reconstruct", after="test")
    compare("step", "chain_steps", after="step", apply=".transform test")
    compare("full", "inverse_pca", after="test")
    compare("full", "retained_components", "0.9")
    compare("full", "truncate_pca", "2", apply=".transform test")
    compare("scaler", "inverse_standardize", after="test")
    batches.append(
        (
            DATA
            + """
my train = transpose [x, y, probs]
my test = [[1,4,3],[5,2,7]]
my step = robust_scaler train
my full = pca train
my scaler = standardizer train
""",
            checks,
        )
    )

    checks = []
    compare("x", "window", "3", apply=".median")
    compare("x", "rolling_min rolling_max rolling_variance", "3")
    compare("x", "rolling_quantile", "4 0.25")
    compare("x", "rolling_covariance rolling_correlation rolling_slope", "3", "y")
    compare("x", "expanding_mean expanding_sd expanding_variance")
    compare("x", "expanding_covariance expanding_correlation", after="y")
    compare("x", "ewm_mean ewm_sd ewm_variance", "0.35")
    compare("x", "ewm_covariance ewm_correlation", "0.35", "y")
    batches.append((DATA, checks))

    checks = []
    compare("x", "decompose decompose_multiplicative", "4")
    compare("x", "ses", "0.4", apply=".summary")
    compare("x", "holt", "0.4 0.3", apply=".summary")
    compare("x", "holt_winters holt_winters_multiplicative", "4 0.4 0.3 0.2", apply=".summary")
    compare("m", "forecast", "5")
    compare("m", "update_smoothing", after="[15,24]", apply=".summary")
    batches.append(
        (
            """
my x = [10,15,12,9,10,18,16,12,15,20,17,13]
my m = holt_winters 4 0.4 0.3 0.2 x
""",
            checks,
        )
    )

    checks = [
        ("beta_update", "(indicators.beta_update prior).summary", "(beta_update prior 4 6).summary")
    ]
    compare("x", "normal_update", "(normal_prior 0 3 2)", apply=".summary")
    compare("x", "normal_inverse_gamma_update", "(normal_inverse_gamma 0 3 2 1)", apply=".summary")
    compare("observed", "dirichlet_update", "(dirichlet_prior alpha)", apply=".summary")
    compare("ps", "dirichlet_logpdf ddirichlet", "alpha")
    compare("observed", "multinomial_logpmf dmultinom", "ps")
    compare("observed", "dirichlet_multinomial_logpmf ddirichlet_multinomial", "alpha")
    compare("alpha", "rdirichlet", "42 3")
    compare("alpha", "rmultinom", "42 5 6")
    batches.append(
        (
            DATA
            + """
my prior = beta_prior 1 2
my observed = [2,5,1]
my alpha = [1.5,3,0.25]
my ps = [0.2,0.3,0.5]
""",
            checks,
        )
    )

    checks = []
    compare(
        "x",
        "euclidean manhattan chebyshev canberra cosine_distance correlation_distance hamming_distance",
        after="y",
    )
    compare("indicators", "jaccard_distance", after="[false,true,false,true,false,true]")
    compare("rows", "distances_to", "manhattan", "[[1],[5]]")
    compare("rows", "with_metric", "manhattan", apply=".distance 0 1")
    compare("rows", "pairwise_distances")
    compare("ds", "precomputed", apply=".distance 0 1")
    compare("cloud", "distance", after="1 3")
    compare("cloud", "condensed_distances distance_matrix")
    batches.append((DATA + "my ds = pairwise_distances rows\nmy cloud = precomputed ds\n", checks))

    checks = []
    compare("rows", "hclust", '"ward"', apply=".linkage_matrix")
    compare("cloud", "linkage", '"single"', apply=".cut 2")
    compare("rows", "dbscan", "1.1 3")
    compare("cloud", "density_clusters", "1.1 3")
    compare("cloud", "silhouettes", after="partition")
    compare(
        "rows",
        "silhouette_samples silhouette_score calinski_harabasz davies_bouldin",
        after="partition",
    )
    compare(
        "partition",
        "partition_scores rand_score adjusted_rand_score fowlkes_mallows mutual_info_score normalized_mutual_info",
        after="[1,2,1,2,3,3]",
    )
    batches.append(
        (DATA + "my partition = [3,3,3,7,7,7]\nmy cloud = with_metric manhattan rows\n", checks)
    )

    checks = []
    compare("x", "jackknife_pairs", "delta", "y")
    compare("x", "bootstrap_pairs bootstrap_two", "42 9 delta", "y")
    compare("x", "bootstrap_fit", "42 9 mean", apply=".summary")
    compare("x", "bootstrap_pairs_fit", "42 9 delta", "y", apply=".summary")
    compare("x", "bootstrap_summary", "3")
    compare("x", "normal_bootstrap_interval", "0.9 3")
    compare("x", "studentized_interval", "0.9 3 1.2", "y")
    compare("x", "bca_interval", "0.9 3", "y")
    compare("x", "bca_adjustment", "3", "y")
    compare("g", "weighted_resample", "17 5 probs")
    compare("x", "weighted_bootstrap", "17 7 probs mean")
    compare("x", "stratified_bootstrap", "17 7 g median")
    compare("x", "block_bootstrap circular_bootstrap", "17 7 3 mean")
    checks.append(("block_indices", "x.block_indices 17 2 true", "block_indices 17 2 6 true"))
    compare("x", "permutation_test permutation_swaps", "17 9 delta", "y")
    compare("x", "permutation_association", "17 9 pearson", "y")
    compare("x", "exact_swaps", "64 delta", "y")
    compare("[1,3]", "exact_permutation", "10 delta", "[2,3,4]")
    batches.append((DATA + "my delta a b = mean a - mean b\n", checks))

    checks = []
    compare("x", "logrank", after="indicators y indicators")
    compare("curve", "as_survival_curve", apply=".survival_probability 3")
    compare("t", "step_survival", after="p", apply=".survival_probability 2")
    compare("d", "survival_values", after="[0,1,2,4]")
    compare("d", "conditional_survival", after="1 2")
    compare("curve", "at_risk cumulative_hazard_at", after="3")
    compare("curve", "survival_quantile", "0.5")
    compare("curve", "survival_interval", "0.9")
    compare("curve", "restricted_mean", "4")
    compare("curve", "rmst_interval", "0.9 4")
    compare("x", "cumulative_incidence", "2", "[0,2,1,2,1,0]")
    compare("x", "concordance concordance_index", after="indicators y")
    batches.append(
        (
            DATA
            + """
my curve = kaplan_meier x indicators
my t = [1,2,3]
my p = [0.8,0.4,0.2]
my d = step_survival t p
""",
            checks,
        )
    )

    checks = []
    compare("a", "matvec solve_spd", after="[1,2,4]")
    compare("a", "matmul", after="rows3")
    compare("rows3", "crossprod tcrossprod")
    compare("rows3", "weighted_crossprod", "[3,1,2]")
    compare("a", "cholesky inverse_spd logdet_spd")
    compare("a", "symmetric_eigen", apply=".axes")
    compare("a", "symmetric_eigenvalues")
    compare("a", "factor_spd", apply=".solve [1,2,4]")
    compare("rows3", "mahalanobis", "[0,1] [[3,1],[1,2]]")
    batches.append(
        (
            """
my a = [[4,2,2],[2,10,4],[2,4,6]]
my rows3 = [[2,3],[1,2],[7,4]]
""",
            checks,
        )
    )

    checks = []
    compare("rows", "coxph", "20", "times events", apply=".summary")
    compare("rows", "coxph_ties", '"breslow" 20', "times events", apply=".summary")
    batches.append(
        (
            """
my rows = [[1,0],[2,1],[3,1],[5,0],[6,0],[4,1],[2,1],[1,1],[3,1],[2,0],[1,0],[3,0]]
my times = [1,2,2,3,4,5,5,6,8,9,10,12]
my events = [true,true,true,false,true,true,false,true,false,true,true,false]
""",
            checks,
        )
    )

    checks = []
    compare("plan", "powers", after="[5,6,8]")
    compare("plan", "sample_size", "0.8")
    compare("means", "design_for_means", "0.05 4", apply=".power_at 5")
    compare("means", "power_for_means", "0.05 4", "5")
    batches.append(
        (
            r"""
my plan = design 2 (\n -> 1.0-1.0/n)
my means = [3,5,7]
""",
            checks,
        )
    )

    checks = []
    compare("reg", "predict_rows", after="test")
    compare("near", "neighbor_predictor", apply=".predict test")
    compare("fit", "as_predictor", apply=".predict test")
    compare("logit", "probability_predictor", apply=".predict test")
    compare("counts_fit", "count_predictor", apply=".predict test")
    compare("reg", "compose_predictor", "(z_scaler rows)", apply=".predict test")
    compare("reg", "split_conformal", "0.8", "rows y", apply=".radius")
    compare("cal", "conformal_interval", after="test")
    compare("reg", "ice_curves partial_dependence", "0 [1,3]", "test")
    compare("reg", "permutation_importance", "27 2 mse", "rows y")
    compare("rows", "fit_regressor", "z_scaler (linear_estimator lm)", "y", apply=".predict test")
    compare("rows", "cross_fit", "ids (linear_estimator lm)", "y")
    compare("rows", "evaluate_folds", "ids (knn_estimator 2) mae", "y")
    compare("y", "conformal_radius", "0.8", "x")
    compare("y", "interval_report", "0.8", "low high")
    batches.append(
        (
            DATA
            + MODELS
            + """
my test = [[7],[8]]
my reg = as_predictor fit
my near = knn_regressor 2 rows y
my cal = split_conformal 0.8 reg rows y
my ids = [0,1,2,0,1,2]
my low = [0,0,0,0,0,0]
my high = [8,8,8,8,8,8]
""",
            checks,
        )
    )

    checks = []
    compare("rows", "empirical_covariance precision_matrix partial_correlations ledoit_wolf oas")
    compare("s", "shrunk_covariance", "0.25")
    compare("s", "cov_to_cor")
    compare("rows", "hotelling_test", "[1,3]")
    compare("rows", "paired_hotelling two_sample_hotelling", after="more")
    compare("fit", "hotelling_region", "0.95")
    compare("fit", "hotelling_contrast", "0.95", "[1,-1]")
    batches.append(
        (
            """
my rows = [[1,2],[3,3],[2,6],[5,4],[7,8],[0,4]]
my more = [[1,3],[3,4],[2,3],[3,6],[5,8],[1,4]]
my s = empirical_covariance rows
my fit = hotelling_test [1,3] rows
""",
            checks,
        )
    )

    checks = []
    compare("rows", "fit_gaussian", apply=".pdf [3,4]")
    compare("cov", "gaussian_from", apply=".pdf [3,4]")
    compare("law", "densities log_densities", after="rows")
    batches.append(
        (
            """
my rows = [[1,2],[3,3],[2,6],[5,4],[7,8],[0,4]]
my cov = ledoit_wolf rows
my law = multivariate_t 5 [1,2] [[4,2],[2,10]]
""",
            checks,
        )
    )

    checks = []
    compare("x", "lda qda lda_mle qda_mle", after="labels", apply=".predict_proba rows")
    compare("x", "shrinkage_lda shrinkage_qda", "0.2", "labels", apply=".predict rows")
    batches.append(
        (
            """
my x = [[0,1],[0,2],[1,3],[1,4],[4,3],[4,6],[5,7],[5,8]]
my labels = ["a","a","a","a","b","b","b","b"]
my rows = [[1,2],[3,4],[4,5]]
""",
            checks,
        )
    )

    checks = []
    compare("x", "qq_normal")
    compare("x", "qq_plot pp_plot ks_one_sample cdf_distances", "law")
    compare("x", "qq_samples", "[0.1,0.25,0.7]", "y")
    batches.append(("use std::stats::laws::*\n" + DATA + "\nmy law = normal 3 2\n", checks))

    checks = []
    compare(
        "a",
        "shapiro_wilk shapiro_francia skew_test kurtosis_test normal_test anderson_normal cvm_normal",
    )
    batches.append(("my a = [1,3,4,2,5,9,5,4,2,1]\n", checks))

    checks = []
    compare(
        "x",
        "fit_normal fit_lognormal fit_exponential fit_laplace fit_uniform fit_rayleigh "
        "fit_pareto fit_gamma fit_inverse_gamma fit_weibull fit_gumbel fit_logistic fit_loglogistic",
        apply=".summary",
    )
    compare("probs", "fit_beta", apply=".summary")
    compare("gamma_fit", "aic bic aicc")
    compare("ic", "akaike_weights")
    batches.append((DATA + "\nmy gamma_fit = fit_gamma x\nmy ic = [11.0, 14.0, 16.0]\n", checks))

    checks = []
    compare("x", "ks_statistic cvm_statistic anderson_statistic", "law")
    compare("x", "parametric_gof", "19 4 fit_exponential ks_statistic")
    compare("x", "lilliefors", "19 4")
    batches.append((DATA + "\nmy law = x.fit_normal\n", checks))

    checks = []
    compare("counts_data", "fit_poisson fit_geometric fit_negative_binomial", apply=".summary")
    compare("counts_data", "fit_binomial", "8", apply=".summary")
    compare("labels", "fit_categorical", apply=".summary")
    checks.append(("fit_bernoulli", "flags.fit_bernoulli.summary", "(fit_bernoulli 3 5).summary"))
    setup = """
my counts_data = [0,8,4,1,6,1]
my labels = ["blue","white","blue","red","blue","white"]
my flags = [true,false,true,true,false]
"""
    batches.append((setup, checks))

    checks = []
    compare("g", "encode_factor", '["A","B","C"] (sum_contrasts 3)')
    compare("[0,1,2]", "contrast_rows", "(helmert_contrasts 3)")
    compare("rows", "bind_features interaction_block cross_features", "", "z")
    compare("model", "as_estimates", apply=".estimates")
    compare("model", "as_fitted", "", "y", apply=".fitted_pairs")
    compare("b", "estimates")
    compare("b", "wald_table", "0.95")
    compare("b", "student_table", "0.95 4")
    compare("v", "fitted_pairs")
    setup = """
my z = g.encode_factor ["A","B","C"] (sum_contrasts 3)
my model = rows.lm y
my b = model.as_estimates
my v = model.as_fitted y
"""
    batches.append((DATA + setup, checks))

    checks = []
    compare(
        "rows", "binomial_glm binomial_probit binomial_cloglog", "60", "hits ns", apply=".summary"
    )
    compare("rows", "logit_fit probit_fit cloglog_fit", "60", "binary", apply=".summary")
    compare("rows", "poisson_glm", "60", "hits", apply=".summary")
    compare("rows", "poisson_offset", "60 offset", "hits", apply=".summary")
    compare("rows", "poisson_exposure", "60 x", "hits", apply=".summary")
    compare("rows", "negative_binomial_fit", "60 2.5", "hits", apply=".summary")
    compare("rows", "negative_binomial_offset", "60 2.5 offset", "hits", apply=".summary")
    compare("rows", "gamma_glm inverse_gaussian_glm", "80", "x", apply=".summary")
    setup = """
my hits = [1,0,3,1,3,2]
my ns = [2,3,4,4,3,3]
my offset = [0.0,0.7,0.3,0.4,-0.1,0.6]
"""
    batches.append((DATA + setup, checks))

    checks = []
    compare("y", "two_way_anova", "a b")
    compare("x", "ancova", "0.95 a", "y")
    compare("x", "parallel_slopes", "a", "y")
    compare("x", "nested_f_test", "", "z y")
    compare("crossed", "sequential_anova partial_anova", "[1,1,1]", "y")
    compare("fit", "linear_hypothesis", "[[0,1]] [0]")
    compare("scores", "repeated_anova paired_comparisons sphericity_epsilon mauchly_test")
    setup = """
my a = ["u","u","u","u","u","v","v","v","v","v","v"]
my b = ["c","c","d","d","d","c","c","c","c","d","d"]
my y = [2,4,8,6,7,3,7,8,10,11,12]
my x = [[1],[2],[3],[4],[5],[2],[4],[6],[8],[10],[12]]
my z = a.treatment ["u","v"]
my crossed = z.cross_features (b.treatment ["c","d"])
my fit = x.lm y
my scores = [[6,8,10,8],[5,7,8,11],[6,6,8,8],[9,12,10,9],[7,13,14,13],[4,6,6,11]]
"""
    batches.append((setup, checks))

    checks = []
    compare("x", "random_intercept random_intercept_ml", "g", "y", apply=".summary")
    compare("x", "random_slope random_slope_ml", "g z", "y", apply=".summary")
    setup = """
my g = ["a","a","a","b","b","b","c","c","c","d","d","d"]
my y = [1,3,3,6,6,9,9,11,12,2,2,5]
my x = [[0],[1],[2],[0],[1],[2],[0],[1],[2],[0],[1],[2]]
my z = [1,2,3,1,2,3,1,2,3,1,2,3]
"""
    batches.append((setup, checks))

    checks = []
    compare("x", "local_level", "0 1 0.4 0.6", apply=".summary")
    compare("x", "local_trend", "[0,1] [[2,0],[0,1]] 0.4 0.2 0.6", apply=".summary")
    compare("x", "kalman_filter", "level rows", apply=".summary")
    compare("observations_data", "kalman_missing", "level rows", apply=".smooth.means")
    setup = """
my level = level_state 0 1 0.4 0.6
my observations_data = {values:x,present:indicators}
"""
    batches.append((DATA + setup, checks))

    checks = []
    compare("ar", "ar_stationary")
    compare("ma", "ma_invertible")
    compare("ar", "arma_impulse", "", "ma 10")
    compare("x", "arma_response", "ar ma")
    compare("x", "arma_innovations", "ar ma 0")
    compare("x", "arima_css", "60 0 0 1 true", apply=".summary")
    compare("x", "arima_fit", "1 0 1", apply=".summary")
    compare("x", "select_arima", "2 0 1", apply=".aicc")
    setup = """
my ar = [0.5]
my ma = [0.2]
my x = (simulate_arma 123 80 30 ar ma 0 1).values
"""
    batches.append((setup, checks))

    checks = []
    compare("position", "leapfrog", "0.1 4 gradient", "[0.2,-0.7]")
    compare("position", "metropolis", "8 4 6 [0.7,0.9] target", apply=".samples")
    compare("position", "hmc", "7 5 8 0.1 3 target gradient", apply=".samples")
    compare("prior", "metropolis_law", "9 3 7 [0.5,1.1]", "position", apply=".samples")
    compare("prior", "hmc_law", "6 1 6 0.5 4", "gradient position", apply=".samples")
    compare("chain", "shortest_interval", "0.6")
    compare("chains", "posterior_summary", "0.9")
    compare("chains", "split_rhat rhat chain_diagnostics mean_ess bulk_ess tail_ess mcse_mean")
    compare("chains", "quantile_ess", "0.4")
    setup = """
my target(x: list float) = -0.5*(x[0]*x[0]+x[1]*x[1])
my gradient(x: list float) = [-x[0],-x[1]]
my position = [0,1]
my prior = multivariate_normal [0,0] [[1,0],[0,1]]
my chain = [0.3,0.5,1.3,-1,1,3.5,1,-0.4,-1,2.5,3,4]
my chains = [chain,[1.5,2.3,1.4,1.5,-1,3,1,2.5,3.1,3,1.7,2.8]]
"""
    batches.append((setup, checks))

    checks = []
    compare("rows", "bayes_lm", "0.5 2 1", "y", apply=".summary")
    compare("prior_mean", "linear_prior", "", "[[1,0.5],[0.5,2]] 1.5 1", apply=".summary")
    batches.append((DATA + "\nmy prior_mean = [1,0]\n", checks))

    checks = []
    compare("rows", "propensity_scores", "50", "d")
    compare(
        "d",
        "ate_weights att_weights atc_weights overlap_weights matching_weights stabilized_weights",
        "",
        "p",
    )
    compare("p", "weight_ess")
    compare("p", "propensity_support", "0.35")
    compare("rows", "balance_table", "weights", "d")
    compare("d", "weighted_effect", "weights", "y", apply=".summary")
    compare("d", "ipw_ate ipw_att ipw_atc overlap_effect", "", "p y", apply=".summary")
    compare("treated", "regression_ate", "", "control")
    compare("d", "augmented_outcomes", "", "p treated control y")
    compare("d", "aipw_ate", "", "p treated control y", apply=".summary")
    compare("d", "aipw_att", "", "p control y", apply=".summary")
    compare("d", "aipw_atc", "", "p treated y", apply=".summary")
    compare("rows", "crossfit_nuisance", "ids training_mean training_mean", "d y")
    compare("rows", "crossfit_aipw", "50 ids", "d y", apply=".ate.summary")
    compare("d", "difference_in_differences", "", "control y", apply=".summary")
    compare("d", "repeated_did", "", "post y", apply=".test")
    setup = r"""
my d = [1,1,0,1,0,0,1,0,1,0,1,0]
my y = [3,4,5,4,2,2,3,1,6,5,8,5]
my rows = [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
my p = propensity_scores 50 rows d
my weights = ate_weights d p
my ids = [0,1,2,1,2,0,2,0,0,1,1,2]
my post = [1,0,1,0,1,0,0,1,1,0,0,0]
my treated = y.map: \v -> v+0.5
my control = y.map: \v -> v-0.3
my training_mean x labels (test: list (list float)) = test.map: \_ -> mean labels
"""
    batches.append((setup, checks))

    checks = []
    compare("endogenous", "iv_first_stage", "controls", "instruments")
    compare("endogenous", "iv_fit", "controls", "instruments y", apply=".summary")
    compare("endogenous", "anderson_rubin_test", "[1] controls", "instruments y")
    compare("x", "iv_simple", "", "z y", apply=".summary")
    setup = r"""
my x = [1,3,2,5,6,8,8,10]
my y = [2,6,3,6,8,12,16,12]
my z = [0,1,2,3,4,5,6,7]
my instruments = [[0,0],[1,0],[2,1],[3,0],[4,2],[5,1],[6,0],[7,1]]
my endogenous = x.map: \v -> [v]
my controls = [[2],[3],[0],[1],[2],[4],[1],[2]]
"""
    batches.append((setup, checks))

    checks = []
    compare("x", "equal_breaks", "5")
    compare("x", "sturges_bins fd_width histogram_breaks ecdf_points bandwidth_nrd0")
    compare("x", "histogram_data", "[0,2,4,6,10]")
    compare("x", "density_grid", "10 0.5")
    compare("x", "box_summary", "1.5")
    compare("x", "qq_line", "law")
    compare("law", "qq_band", "0.95", "7")
    batches.append(("use std::stats::laws::*\n" + DATA + "\nmy law = normal 0 1\n", checks))

    checks = []
    compare("x", "orthogonal_poly", "3", apply=".width")
    compare("nodes", "bspline_basis", "3", apply=".width")
    compare("x", "bspline_df", "3 4", apply=".breaks")
    compare("x", "bspline_weights", "3 nodes")
    compare("nodes", "natural_spline", apply=".width")
    compare("x", "natural_spline_df", "4", apply=".breaks")
    compare("basis", "basis_rows", "", "x")
    compare("basis", "basis_derivatives", "1", "x")
    compare("basis", "basis_step", apply=".forward [4.5]")
    compare("basis", "curve_regression", "", "x y", apply=".summary")
    setup = """
my x = [1,2,2,3,4,5,6,8,9,10]
my y = [2,4,3,5,7,8,4,6,7,9]
my nodes = [1,3,6,10]
my basis = natural_spline nodes
"""
    batches.append((setup, checks))

    checks = []
    compare("rows", "negative_binomial_exposure", "60 2.5 exposure", "y", apply=".summary")
    compare("rows", "glm_nb", "60", "y", apply=".summary")
    compare("rows", "glm_nb_offset", "60 offset", "y", apply=".summary")
    compare("rows", "glm_nb_exposure", "60 exposure", "y", apply=".summary")
    setup = """
my rows = [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
my y = [0,3,0,7,3,1,0,9,3,17,19,2]
my exposure = [1,2,1,1,3,1,2,1,2,1,2,3]
my offset = [0,0.7,0,0,1.1,0,0.7,0,0.7,0,0.7,1.1]
"""
    batches.append((setup, checks))

    checks = []
    compare("x", "lm_origin", after="y", apply=".summary")
    compare("x", "weighted_lm_origin", "w", "y", apply=".summary")
    setup = """
my x = [[1,3],[3,0],[2,1],[4,3],[5,6]]
my y = [2,1,4,9,21]
my w = [3,1,4,2,2]
"""
    batches.append((setup, checks))

    checks = []
    compare("x", "adf_no_constant adf_test adf_trend adf_quadratic", "1")
    compare("x", "adf_aic adf_bic adf_trend_aic adf_trend_bic", "3")
    compare("x", "long_run_variance kpss_test kpss_trend", "2")
    compare("x", "kpss_auto kpss_trend_auto")
    setup = """
my x = [0,4,3,5,4,8,10,1,1,1,0,3,1,4,3,8,2,4,7,9,2,1]
"""
    batches.append((setup, checks))

    checks = []
    compare("rows", "coxph_efron coxph_breslow", "30", "times events", apply=".summary")
    compare("fit", "hc0_vcov hc1_vcov hc2_vcov hc3_vcov", after="rows")
    compare("fit", "hc0_table hc1_table hc2_table hc3_table", "0.95", "rows")
    compare(
        "rows",
        "hclust_single hclust_complete hclust_average hclust_weighted hclust_ward",
        apply=".linkage_matrix",
    )
    compare(
        "space",
        "linkage_single linkage_complete linkage_average linkage_weighted linkage_ward",
        apply=".linkage_matrix",
    )
    setup = """
my rows = [[1,0],[2,1],[3,1],[5,0],[6,0],[4,1],[2,1],[1,1],[3,1],[2,0],[1,0],[3,0]]
my times = [1,2,2,3,4,5,5,6,8,9,10,12]
my events = [true,true,true,false,true,true,false,true,false,true,true,false]
my fit = rows.lm times
my space = rows.pairwise_distances.precomputed
"""
    batches.append((setup, checks))

    checks = []
    compare("x", "gap_log_w", "2 [0,0,1,1]")
    compare("x", "gap_log_curve", "1 2 assign")
    compare("x", "gap_box", apply=".lower")
    compare("x", "gap_pca_box", apply=".axes")
    compare("x", "gap_from_samples", "2 2 assign [a,b]", apply=".gaps")
    compare("x", "gap_original", "31 2 1 2 assign", apply=".expected")
    compare("x", "gap_statistic", "31 2 2 2 assign", apply=".simulations")
    setup = """
my x = [[0.0,2.0],[0.5,1.0],[8.0,3.0],[7.0,4.0]]
my assign k rows = (pam k rows).labels
my a = (gap_sample 1 x.gap_box).values
my b = (gap_sample 9 x.gap_pca_box).values
"""
    batches.append((setup, checks))

    checks = []
    compare("survey", "gower", apply=".gower_condensed")
    compare("survey", "gower_at", "[2,0]", apply=".gower_matrix")
    compare("survey", "gower_by", "terms", apply=".gower_details 0 1")
    setup = """
use std::stats::dataframe::*
my survey = dataframe [int_column "age" [5,7,4],bool_column "y" [true,false,false],
    str_column "size" ["M","S","L"]]
my terms = [gower_ordered 2 ["S","M","L"],gower_symmetric 1]
"""
    batches.append((setup, checks))

    checks = []
    compare("rows", "pam", "2", apply=".medoids")
    compare("rows", "pam_from", "[0,1]", apply=".history")
    compare("space", "assign_medoids", "[0,1]", apply=".distances")
    compare("space", "pam_distances", "2", apply=".labels")
    compare("size", "indexed_distances", after="between", apply=".condensed_distances")
    compare("space", "pcoa", "2", apply=".coordinates")
    compare("space", "pcoa_lingoes", "2", apply=".correction")
    compare("space", "weighted_pcoa", "[2,1,3,5,4,6] 2", apply=".stress")
    compare("space", "weighted_pcoa_lingoes", "[2,1,3,5,4,6] 2", apply=".eigenvalues")
    compare("rows", "pcoa_rows", "2", apply=".positive_goodness")
    compare("space", "farthest_landmarks", "4 3", apply=".nearest")
    compare("space", "landmark_pcoa", "[2,5,1,3] 2", apply=".fit.coordinates")
    compare("space", "landmark_pcoa_lingoes", "[2,5,1,3] 2", apply=".fit.correction")
    compare("space", "weighted_landmark_pcoa", "[2,1,3,5] [2,5,1,3] 2", apply=".fit.stress")
    compare("space", "weighted_landmark_pcoa_lingoes", "[2,1,3,5] [2,5,1,3] 2", apply=".fit.eigenvalues")
    compare("space", "pam_distances_from", "[3,5]", apply=".swaps")
    compare("rows", "clara", "174 3 4 2", apply=".fit.labels")
    compare("rows", "clara_samples", "2 samples", apply=".scores")
    compare("space", "clara_distances", "174 3 4 2", apply=".sample")
    compare("space", "clara_distance_samples", "2 samples", apply=".fit.medoids")
    compare("rows", "diana", apply=".linkage_matrix")
    compare("rows", "diana_groups", "3")
    compare("space", "diana_distances", apply=".leaf_heights")
    compare("space", "diana_distance_groups", "3")
    setup = """
my rows = [[0.0,1],[0.3,2],[1.0,1],[6.0,3],[8.0,2],[9.0,0]]
my space = rows.with_metric manhattan
my size = builtin::length rows
my between i j = manhattan rows[i] rows[j]
my samples = [[0,1,3,4],[1,2,4,5]]
"""
    batches.append((setup, checks))

    checks = []
    compare("rows", "breusch_pagan breusch_pagan_normal white_test", after="e")
    compare("e", "arch_lm", "3 1")
    compare("e", "arch_test", "2")
    compare("rows", "breusch_godfrey", "2", "y")
    compare("rows", "reset_test", "3", "y")
    compare("x", "granger_test granger_lags", "3", "y")
    compare("rows", "chow_test", "10", "y")
    compare("rows", "goldfeld_quandt", "8 11", "y")
    setup = """
my y = [0,4,3,5,4,8,10,1,1,1,0,3,1,4,3,8,2,4,7,9,2,1]
my x = [1,2,7,2,4,2,5,2,7,9,9,1,7,5,0,8,1,2,4,2,1,2]
my rows = x.map: \\v -> [v]
my e = (lm rows y).residuals
"""
    batches.append((setup, checks))

    checks = []
    compare("ids", "factor_ids")
    compare("ids", "match_ids", after="[2,3,10]")
    compare("y", "demean", "ids")
    compare("y", "two_way_demean", "ids t")
    compare("x", "within_rows", "ids")
    compare("x", "two_way_within", "ids t")
    compare("x", "fixed_effects", "ids", "y", apply=".summary")
    compare("x", "two_way_fixed_effects", "ids t", "y", apply=".summary")
    setup = """
my ids = [2,2,2,2,2,3,3,3,4,4,4,4]
my t = [1,2,3,4,5,1,3,4,2,3,4,5]
my x = [[0],[1],[2],[3],[5],[0],[3],[1],[1],[3],[2],[0]]
my y = [0,4,3,5,4,8,10,1,1,1,0,3]
"""
    batches.append((setup, checks))

    checks = []
    setup = """
my a = 0.0
my f x = x*x-2.0
my x = [2.0,-1.0]
my q v = v[0]*v[0]+2.0*v[1]*v[1]
my g v = [2.0*v[0],4.0*v[1]]
my fg v = (q v,g v)
my cov = [[1.0,0.1],[0.1,0.5]]
"""
    compare("a", "derivative_at", "f")
    compare("a", "derivative_step", "0.001 f")
    compare("x", "gradient_at hessian_at", "q")
    compare("x", "gradient_step hessian_step", "0.002 q")
    compare("x", "jacobian_at", "g")
    compare("x", "jacobian_step", "0.002 g")
    compare("x", "delta_method", "0.9 q", "cov")
    compare("x", "delta_covariance", "g", "cov")
    compare("a", "solve_root golden_minimize", "100 1.0e-9 f", "2.0")
    compare("a", "uniroot minimize_scalar maximize_scalar", "f", "2.0")
    compare("x", "bfgs", "60 1.0e-7 q g")
    compare("x", "bfgs_joint", "60 1.0e-7 fg")
    compare("x", "bfgs_numeric", "60 1.0e-7 q")
    batches.append((setup, checks))

    checks = []
    setup = """
my ids = [1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5]
my z = [0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3]
my x = z.map: \\v -> [v]
my y = [5,8,8,11,9,12,17,18,1,3,4,8,2,7,10,12,6,6,7,8]
"""
    compare(
        "x",
        "random_intercept_slope random_intercept_slope_ml independent_intercept_slope independent_intercept_slope_ml",
        "ids z",
        "y",
        apply=".summary",
    )
    batches.append((setup, checks))

    checks = []
    setup = """
my x = [[-2],[-1],[0],[1],[2]]
my counts = [[8,2,1],[7,4,2],[4,8,5],[3,2,5],[2,2,7]]
my levels = [4,-1,8]
my rows = [[0],[0],[1],[2],[2],[3],[3],[1],[0],[1],[2],[3]]
my y = [-1,4,4,8,-1,4,8,8,8,-1,4,-1]
my m = x.grouped_multinomial 80 levels counts
"""
    compare(
        "rows", "multinomial_logit ordinal_logit ordinal_probit", "80 levels", "y", apply=".summary"
    )
    compare(
        "x",
        "grouped_multinomial grouped_ordinal_logit grouped_ordinal_probit",
        "80 levels",
        "counts",
        apply=".summary",
    )
    compare("y", "confusion_counts", "levels", "(m.predict rows)")
    compare("m", "category_ids")
    compare(
        "m",
        "category_probabilities category_log_probabilities predict_categories category_margins",
        after="rows",
    )
    compare("m", "category_accuracy category_loss", after="rows y")
    compare("m", "category_change", "0 1 2", "rows")
    batches.append((setup, checks))

    checks = []
    setup = """
my t = [["y","x","g"],["3","0","A"],["1","0","B"],["5","1","A"],["4","1","B"],
         ["7","2","A"],["8","2","B"],["11","3","A"],["10","3","B"],["NA","1","C"]]
my s = model_frame 0 [1] [2] t
my d = s.design
my p = as_predictor (s.fit lm)
my future = [["g","x"],["A","3"],["NA","1"],["B","0"]]
my coding j k = sum_contrasts k
my y = [0,2,1]
"""
    compare("t", "column_at numeric_column_at", "0")
    compare("t", "required_column_at", "1")
    compare("t", "select_columns_at complete_rows_at", "[1,0]")
    compare("t", "fit_imputer_at", "mean [1,0]")
    compare("t", "model_frame", "0 [1] [2]", apply=".summary")
    compare("t", "contrasted_frame", "coding 0 [1] [2]", apply=".rows")
    compare("s", "add_interaction", "1 2", apply=".rows")
    compare("s", "frame_partial_anova frame_sequential_anova")
    compare("s", "fit_frame", "lm", apply=".coefficients")
    compare("d", "design_rows", after="future")
    compare("d", "table_predictions", "p", "future")
    compare("y", "restore_column", "5 [0,2,4]")
    batches.append((setup, checks))

    checks = []
    setup = """
my x = [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
my y = [2.0,3.0,7.0,7.0,12.0,13.0,11.0,17.0,18.0,19.0,20.0,91.0]
my predicted = y.map: \\v -> 0.0
"""
    compare("y", "huber_weights bisquare_weights", "3.0")
    compare("y", "huber_loss", "3.0", "predicted")
    compare("y", "pinball_loss", "0.6", "predicted")
    compare("x", "huber_fit bisquare_fit median_fit", "100", "y", apply=".summary")
    compare("x", "huber_regression", "100 1.5", "y", apply=".summary")
    compare("x", "bisquare_regression", "100 4.0", "y", apply=".summary")
    compare("x", "quantile_fit", "70 0.7", "y", apply=".summary")
    compare("x", "quantile_regression", "70 1.0e-9 0.7", "y", apply=".summary")
    batches.append((setup, checks))

    checks = []
    setup = """
my x = [[0.5],[1],[1.5],[2],[3],[5],[8],[12]]
my y = [1.9,3.2,4.4,4.7,6.1,7.3,7.9,8.8]
my f b row = b[0]*row[0]/(b[1]+row[0])
my jac b row =
    my den = b[1]+row[0]
    [row[0]/den,-b[0]*row[0]/(den*den)]
my w = [1,2,3,4,1,2,3,4]
my initial = [8.0,1.0]
my m = x.nls 80 initial f y
"""
    compare("x", "nls", "80 initial f", "y", apply=".summary")
    compare("x", "weighted_nls", "80 w initial f", "y", apply=".summary")
    compare("x", "nls_gradient", "80 initial f jac", "y", apply=".summary")
    compare("x", "weighted_nls_gradient", "80 w initial f jac", "y", apply=".summary")
    compare("m", "nls_vcov")
    compare("m", "nls_mean_interval nls_prediction_interval", "0.9", "x")
    compare("m", "nls_weighted_interval", "0.9 w", "x")
    batches.append((setup, checks))

    checks = []
    setup = """
use std::stats::laws::*
my xs = [0,1,3,4,5]
my ys = [2,3,-2,1,7]
my f x = 1.0/(1.0+x*x)
my g x = x*x
my z = normal 0 1
my r = poisson 4
my h k = 1.0*k
"""
    compare("ys", "trapezoid cumulative_trapezoid simpson cumulative_simpson", "xs")
    compare("f", "integrate", after="0 2")
    compare("f", "quadrature", "100 1.0e-8 1.0e-8", "0 3")
    compare("f", "integrate_real integrate_positive")
    compare("xs", "integrate_breaks", "f")
    compare("z", "expected_value", "g")
    compare("z", "truncated_expectation", "0 1 g")
    compare("r", "truncated_count_expectation", "1 8 h")
    batches.append((setup, checks))

    checks = []
    setup = """
my samples = [[3,5,5,8],[7,7,12,15],[15,18,19,21]]
"""
    compare("samples", "tukey_hsd games_howell", "0.95")
    compare("samples", "group_contrast scheffe_contrast", "0.95 [-1,0.5,0.5]")
    batches.append((setup, checks))

    checks = []
    setup = """
my t = [["hits","x","g","total","time"],["2","0","A","5","1"],["3","0","B","5","2"],
         ["7","NA","A","10","100"],["1","1","A","4","1"],["5","1","B","8","1"],
         ["8","2","A","11","2"],["8","2","B","12","1"]]
my counts = t.count_frame 0 [1] [2]
my rates = t.exposure_frame 0 4 [1] [2]
my grouped = t.trial_frame 0 3 [1] [2]
my model = rates.fit (poisson_exposure 60)
my future = [["g","time","x"],["A","3","1"],["NA","4","2"],["B","3","1"]]
my coding j k = sum_contrasts k
"""
    compare("t", "integer_column_at count_column_at", "1")
    compare("t", "required_integer_column_at required_count_column_at", "0")
    compare("t", "count_frame", "0 [1] [2]", apply=".summary")
    compare("t", "exposure_frame", "0 4 [1] [2]", apply=".summary")
    compare("t", "trial_frame", "0 3 [1] [2]", apply=".summary")
    compare("t", "contrasted_count_frame", "coding 0 [1] [2]", apply=".rows")
    compare("t", "contrasted_exposure_frame", "coding 0 4 [1] [2]", apply=".rows")
    compare("t", "contrasted_trial_frame", "coding 0 3 [1] [2]", apply=".rows")
    compare("counts", "fit_counts", "(poisson_glm 60)", apply=".summary")
    compare("rates", "fit_rates", "(poisson_exposure 60)", apply=".summary")
    compare("grouped", "fit_trials", "(binomial_glm 60)", apply=".summary")
    compare("rates", "exposure_rows", after="future")
    compare("rates", "exposure_predictions", "model", "future")
    batches.append((setup, checks))

    checks = []
    setup = """
my data = [["x","label"],["0","B"],["0",""],["0","A"],["0","A"],["0","C"],
           ["NA","Z"],["1","A"],["1","B"],["1","C"],["1","C"],["2","NA"]]
my s = data.label_frame 1 [0] []
my future = [["x"],["0"],["NA"],["1"]]
my m = s.fit_in [1,0,2] (multinomial_logit 100)
my other = [["y","group"],["1","X"],["2","Y"],["1","Z"],["2","X"]]
my coding i k = sum_contrasts k
"""
    compare("data", "label_frame", "1 [0] []", apply=".summary")
    compare("other", "contrasted_label_frame", "coding 0 [] [1]", apply=".rows")
    compare("s", "fit_labels", "(multinomial_logit 100)", apply=".summary")
    compare("s", "fit_category_order", "[2,0,1] (ordinal_logit 100)", apply=".summary")
    compare("s", "label_predictions label_probabilities", "m", "future")
    batches.append((setup, checks))

    checks = []
    setup = """
my t = [["a","b","c"],["1","5","2"],["2","7",""],["3","NA","2"],["4","6","2"]]
my cols = t.numeric_columns_at [1,0,2]
my range_sum x y = just: span x + span y
"""
    compare("t", "numeric_columns_at", "[1,0,2]")
    compare("cols", "pairwise_statistic", "range_sum", apply=".summary")
    compare(
        "cols",
        "pairwise_covariance pairwise_pearson pairwise_spearman pairwise_kendall",
        apply=".summary",
    )
    batches.append((setup, checks))

    checks = []
    setup = """
my x = [1.0,3.0,5.0,4.0]
my y = [8.0,4.0,2.0,6.0]
my rows = [[1,8],[3,4],[5,2],[4,6]]
my weights = [0.5,1.0,0.5,0.0]
my counts = [1,2,1,0]
"""
    compare("x", "weighted_variance weighted_sd weighted_psd", "weights")
    compare("x", "weighted_covariance weighted_pcovariance weighted_pearson", "weights", "y")
    for name in ("weighted_median", "weighted_mad"):
        checks.append((name, f"x.{name} weights", f"{name}(weights,x)"))
    compare("x", "weighted_median_r weighted_mad_r", "weights")
    compare("x", "weighted_median_with", "tie_min weights")
    compare("x", "frequency_variance frequency_sd frequency_median frequency_mad", "counts")
    compare("x", "frequency_covariance", "counts", "y")
    compare(
        "rows",
        "weighted_covariance_matrix weighted_empirical_covariance weighted_correlation_matrix",
        "weights",
    )
    compare("rows", "frequency_covariance_matrix", "counts")
    batches.append((setup, checks))

    return batches


def run(binary, program, checks, destination=None):
    lines = "".join(f"say: {method}\nsay: {function}\n" for _, method, function in checks)
    source = program + lines
    if destination is not None:
        destination.write_text(source, encoding="utf-8")
    proc = subprocess.run(
        [binary, "run"],
        input=source,
        check=False,
        text=True,
        capture_output=True,
        timeout=90,
    )
    output = proc.stdout.splitlines()
    if proc.returncode or len(output) != 2 * len(checks):
        raise AssertionError(f"{proc.stderr}\n{lines}\nlast output: {output[-2:]}")
    for i, (_, method, function) in enumerate(checks):
        a, b = output[2 * i : 2 * i + 2]
        if a != b:
            raise AssertionError(f"{method}: {a}\n{function}: {b}")


def verify(binary, write_yu=None):
    source = METHODS.read_text(encoding="utf-8")
    declarations = re.findall(r"^    pub \w+\.(\w+)[^\n]* =", source, re.MULTILINE)
    expected = set(declarations)
    batches = cases()
    tested = {name for _, checks in batches for name, _, _ in checks}
    if expected != tested:
        raise AssertionError(f"missing {expected - tested}, unexpected {tested - expected}")
    imports = (
        "".join(re.findall(r"^use .*\n", source, re.MULTILINE)) + "use std::stats::methods::*\n"
    )
    if write_yu is not None:
        write_yu.mkdir(parents=True, exist_ok=True)
    for group, (setup, checks) in enumerate(batches):
        for start in range(0, len(checks), 24):
            path = None if write_yu is None else write_yu / f"stats_methods_{group:03}_{start:03}.yu"
            run(binary, imports + setup, checks[start : start + 24], path)
    print(f"{len(tested)} statistics methods matched their functions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path, help="save inputs for Wasm or JIT replay")
    args = parser.parse_args()
    verify(args.binary.resolve(), args.write_yu)
