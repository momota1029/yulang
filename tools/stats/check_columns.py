"""Summaries, ordering, grouping and reproducible resampling."""

import math

import numpy as np
from scipy import stats


def summaries(suite):
    x = np.array([3.0, -5.0, 7.0, 8.0, 3.0, 1.0, 0.0, -2.0, 2.0, 7.0, 3.0])
    y = np.array([5.0, 6.0, 4.0, 8.0, 7.0, 1.0, 2.0, 2.0, 3.0, 5.0, 1.0])
    p = [0.0, 0.015, 0.25, 0.5, 0.6, 0.75, 0.94, 1.0]
    setup = f"my x = {x.tolist()}\nmy y = {y.tolist()}\n"
    smooth = [x[0]]
    for value in x[1:]:
        smooth.append(0.75 * smooth[-1] + 0.25 * value)
    # Zeros at the endpoints have no probability mass.
    weighted = [0.0, 2.0, 1.0, 1.0, 0.0]
    sample = [-10.0, 2.0, 5.0, 3.0, 10.0]
    weighted_cases = [
        (f"weighted_quantile {p} {weighted} {sample}", expected)
        for p, expected in [(0.0, 2.0), (0.5, 2.0), (0.51, 3.0), (0.75, 3.0), (1.0, 5.0)]
    ]
    suite.run(
        ["", "::robust", "::series"],
        setup,
        [
            ("sum x", x.sum()),
            ("mean x", x.mean()),
            ("sd x", x.std(ddof=1)),
            ("sem x", stats.sem(x)),
            ("psd x", x.std()),
            ("variance x", x.var(ddof=1)),
            ("pvariance x", x.var()),
            ("center x", x - x.mean()),
            ("zscore x", stats.zscore(x)),
            ("span x", np.ptp(x)),
            ("minimum x", min(x)),
            ("maximum x", max(x)),
            ("rms x", np.sqrt(np.mean(x * x))),
            ("geometric_mean y", stats.gmean(y)),
            ("harmonic_mean y", stats.hmean(y)),
            ("skewness x", stats.skew(x)),
            ("kurtosis x", stats.kurtosis(x)),
            ("trimmed_mean 0.2 x", stats.trim_mean(x, 0.2)),
            ("weighted_mean y x", np.average(x, weights=y)),
            ("weighted_pvariance y x", np.average((x - np.average(x, weights=y)) ** 2, weights=y)),
            ("median x", np.median(x)),
            ("mad x", stats.median_abs_deviation(x)),
            *weighted_cases,
            (r"(tukey_outliers 1.5 [1,2,3,4,19]).map: \x -> if x: 1 else: 0", [0, 0, 0, 0, 1]),
            ("ewma 0.25 x", smooth),
            ("iqr x", stats.iqr(x)),
            (f"x | quantiles {p}", np.quantile(x, p)),
            ("order x", np.argsort(x, kind="stable")),
            ("sorted x", np.sort(x)),
            ("rank x", stats.rankdata(x)),
            ("modes x", [3.0]),
            ("frequencies x", np.column_stack(np.unique(x, return_counts=True))),
            ("ecdf x 3", (x <= 3).mean()),
            ("histogram [-5,0,3,7] x", np.histogram(x, [-5, 0, 3, 7])[0]),
            ("covariance x y", np.cov(x, y)[0, 1]),
            ("pcovariance x y", np.cov(x, y, ddof=0)[0, 1]),
            ("pearson x y", stats.pearsonr(x, y)[0]),
            ("spearman x y", stats.spearmanr(x, y)[0]),
            ("kendall x y", stats.kendalltau(x, y)[0]),
            ("(theil_sen x y).slope", stats.theilslopes(y, x).slope),
            ("(theil_sen x y).intercept", stats.theilslopes(y, x, method="joint").intercept),
            ("winsorize 0.1 0.9 x", np.clip(x, *np.quantile(x, [0.1, 0.9]))),
            ("robust_scale x", (x - np.median(x)) / stats.iqr(x)),
            ("kde 1.25 x 2", stats.gaussian_kde(x, bw_method=1.25 / x.std(ddof=1))(2)[0]),
            ("entropy y", stats.entropy(y)),
            ("entropy [1.0e308,1.0e308]", math.log(2.0)),
            ("gini [1.0e308,1.0e308]", 0.0),
            ("weighted_quantile 0.5 [1.0e308,1.0e308] [1,3]", 1.0),
            ("kl_divergence y y", 0.0),
            ("gini y", np.abs(y[:, None] - y).mean() / (2 * y.mean())),
            ("diff 2 x", x[2:] - x[:-2]),
            ("pct_change 2 y", y[2:] / y[:-2] - 1),
            ("cumsum x", x.cumsum()),
            ("cumprod y", y.cumprod()),
            ("cummin x", np.minimum.accumulate(x)),
            ("cummax x", np.maximum.accumulate(x)),
            ("rolling_sum 4 x", np.convolve(x, np.ones(4), "valid")),
            ("rolling_mean 3 x", np.convolve(x, np.ones(3) / 3, "valid")),
            ("rolling_sd 4 x", [x[i : i + 4].std(ddof=1) for i in range(len(x) - 3)]),
            ("rolling_median 3 x", [np.median(x[i : i + 3]) for i in range(len(x) - 2)]),
            (
                "acf 4 x",
                np.correlate(x - x.mean(), x - x.mean(), "full")[len(x) - 1 : len(x) + 4]
                / (x.var() * len(x)),
            ),
        ],
    )
    rng = np.random.default_rng(617)
    cases = []
    for n in [1, 2, 3, 7, 8, 9, 31, 63, 64, 65, 133, 256]:
        sample = rng.integers(-7, 8, size=n).astype(float)
        data = sample.tolist()
        cases.extend(
            [
                (f"order {data}", sample.argsort(kind="stable")),
                (f"rank {data}", stats.rankdata(sample)),
                (f"quantiles {p} {data}", np.quantile(sample, p)),
            ]
        )
    suite.run([""], "", cases)


def resampling(suite):
    x = np.arange(1.0, 6.0)
    seed = 123
    state = seed
    means = []
    for _ in range(30):
        sample = []
        while len(sample) < len(x):
            state = (state * 16807) % 2147483647
            if state <= 2147483645:
                sample.append(x[(state - 1) % len(x)])
        means.append(np.mean(sample))
    setup = f"""my xs = {x.tolist()}
my batch = bootstrap {seed} 30 mean xs
my keys = ["B","A","B","研","A"]
my grouped = moments_by keys xs
my chunks = merge_moments(moments [1,2],moments [3,4,5])
"""
    suite.run(
        ["", "::sample", "::group"],
        setup,
        [
            ("batch.seed", state),
            ("batch.values", means),
            ("(percentile_interval 0.9 batch.values).upper", np.quantile(means, 0.95)),
            ("(jackknife mean xs).stderr", stats.sem(x)),
            ("(jackknife mean xs).values", [(x.sum() - a) / 4 for a in x]),
            ("(runif 1 3).values", np.array([16807, 282475249, 1622650073]) / 2147483647),
            ("sorted: (shuffle 1 xs).values", x),
            ("grouped.means", [2.0, 3.5, 4.0]),
            ("grouped.pvariances", [1.0, 2.25, 0.0]),
            ("grouped.counts", [2, 2, 1]),
            ("(finish_moments chunks).mean", x.mean()),
            ("(finish_moments chunks).pvariance", x.var()),
            ("(summarize_by median keys xs).values", [2.0, 3.5, 4.0]),
            ('(crosstab keys ["a","b","b","a","b"]).cells', [[1, 1], [0, 2], [1, 0]]),
        ],
    )


# Independently generate the actual draws, including index rejection.
def uniform_indices(seed, size, count, replace):
    pool = list(range(size))
    ids = []
    for _ in range(count):
        n = len(pool)
        limit = 2147483646 // n * n
        seed = seed * 16807 % 2147483647
        while seed > limit:
            seed = seed * 16807 % 2147483647
        j = (seed - 1) % n
        ids.append(pool[j])
        if not replace:
            pool[j], pool[-1] = pool[-1], pool[j]
            pool.pop()
    return seed, np.array(ids)


def partial_shuffles(suite):
    # Check both sides of the storage crossover against the full array.
    checks = []
    for seed in (1, 33, 143, 2147483646):
        for n in (0, 1, 6, 11, 30, 127):
            for size in (4 * n + 2, 4 * n + 3, 8097):
                final, ids = uniform_indices(seed, size, n, False)
                checks.append((f"state_and_indices {seed} {n} {size}", [final, *ids.tolist()]))
    # Fixed small outputs at the size limit and with multiple rejected draws.
    checks.extend(
        [
            ("state_and_indices 42 4 2147483646", [565444343, 705893, 1126542222, 1579310008, 565444342]),
            (
                "state_and_indices 42 7 1073741829",
                [1751246343, 705893, 565444342, 807934825, 421520600, 552121544, 229968127, 677504519],
            ),
        ]
    )
    setup = """my state_and_indices seed n size =
    my x = sample_indices seed n size
    [x.seed]+x.values
"""
    suite.run(["::sample"], setup, checks, atol=0, rtol=0)


def randomized(suite):
    partial_shuffles(suite)

    def delta(x, y):
        return x.mean() - y.mean()

    def extreme(x, y, seed, association):
        pooled = np.concatenate([x, y])
        n = len(y) if association else len(pooled)
        observed = stats.spearmanr(x, y).statistic if association else delta(x, y)
        count = 0
        for _ in range(100):
            seed, ids = uniform_indices(seed, n, n, False)
            if association:
                value = stats.spearmanr(x, y[ids]).statistic
            else:
                value = delta(pooled[ids[: len(x)]], pooled[ids[len(x) :]])
            count += abs(value) >= abs(observed) * (1 - 2e-14)
        return seed, count

    a, b = np.array([1, 3, 5, 2, 4]), np.array([2, 6, 7, 2, 9])
    estimates = []
    seed = 904
    for _ in range(40):
        seed, indices = uniform_indices(seed, 5, 5, True)
        estimates.append(delta(a[indices], b[indices]))
    perm, count = extreme(a, b, 872, False)
    assoc, corr = extreme(a, b, 290, True)
    _, order = uniform_indices(1729, 10, 10, False)
    _, replacement = uniform_indices(123, len(a), 13, True)
    state = 111
    probabilities = []
    for _ in range(8):
        state = state * 16807 % 2147483647
        probabilities.append(state / 2147483647)
    setup = """my a = [1,3,5,2,4]
my b = [2,6,7,2,9]
my delta x y = mean x - mean y
my boot = bootstrap_pairs 904 40 delta a b
my limits = basic_interval 0.95 (delta a b) boot.values
my groups = permutation_test 872 100 delta a b
my pairing = permutation_association 290 100 spearman a b
"""
    suite.run(
        ["", "::sample", "::dist"],
        setup,
        [
            ("boot.values", estimates),
            ("boot.seed", seed),
            ("limits.lower", 2 * delta(a, b) - np.quantile(estimates, 0.975)),
            ("limits.upper", 2 * delta(a, b) - np.quantile(estimates, 0.025)),
            ("groups.seed", perm),
            ("groups.extreme", count),
            ("groups.p_value", (1 + count) / 101),
            ("pairing.seed", assoc),
            ("pairing.extreme", corr),
            ("pairing.p_value", (1 + corr) / 101),
            ("(fold_ids 1729 3 10).values", order % 3),
            ("(resample 123 13 a).values", a[replacement]),
            ("(sample_indices 1729 10 10).values", order),
            ("(simulate 111 8 (qbinom 12 0.3)).values", stats.binom.ppf(probabilities, 12, 0.3)),
            ("(simulate 111 8 (qexp 2)).values", stats.expon.ppf(probabilities, scale=0.5)),
        ],
    )
