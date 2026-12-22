"""Paired confidence intervals, sampling designs and exact permutation counts."""

from bisect import bisect_left, bisect_right
from itertools import combinations, product
from types import SimpleNamespace

import numpy as np
from check_columns import uniform_indices
from scipy import stats


def confidence(suite):
    x = np.array([0, 2, 7, 10, 12, 14, 21, 24])
    y = np.array([3, 2, 4, 2, 11, 4, 23, 14])
    for paired in (False, True):
        n = len(x)
        seed = 14
        draws = []
        data = (x, y) if paired else (x,)

        def statistic(a, b=None, axis=0):
            return np.mean(a if b is None else a - b, axis=axis)

        for _ in range(125):
            seed, idx = uniform_indices(seed, n, n, True)
            draws.append(statistic(*(z[idx] for z in data)))
        values = np.array(draws)
        jack = np.array([statistic(*(np.delete(z, i) for z in data)) for i in range(n)])
        estimate = statistic(*data)
        se = values.std(ddof=1)
        bias = values.mean() - estimate
        u = jack.mean() - jack
        setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my delta a b = mean a - mean b
my fit = x.{"bootstrap_pairs_fit 14 125 delta y" if paired else "bootstrap_fit 14 125 mean"}
my detail = fit.summary
"""
        cases = [
            ("fit.values", values),
            ("fit.jack", jack),
            ("fit.seed", seed),
            ("fit.nobs", len(draws)),
            ("fit.observation 4", values[4]),
            ("fit.stream_summary.mean", values.mean()),
            ("fit.stderr", se),
            ("detail.estimate", estimate),
            ("detail.bias", bias),
            ("detail.corrected", estimate - bias),
            ("fit.adjustment.acceleration", np.sum(u**3) / (6 * (u @ u) ** 1.5)),
            (
                "fit.adjustment.z0",
                stats.norm.ppf(((values < estimate).mean() + (values <= estimate).mean()) / 2),
            ),
        ]
        # Reuse exactly the generated replicates for SciPy's BCa, basic
        # and percentile methods. The original data drive the jackknife.
        res = SimpleNamespace(bootstrap_distribution=values)
        for method in ["bca", "percentile", "basic"]:
            result = stats.bootstrap(
                data,
                statistic,
                paired=paired,
                n_resamples=0,
                bootstrap_result=res,
                method=method,
                confidence_level=0.95,
            )
            cases.extend(
                [
                    (f"(fit.{method} 0.95).lower", result.confidence_interval.low),
                    (f"(fit.{method} 0.95).upper", result.confidence_interval.high),
                ]
            )
        bounds = stats.norm.interval(0.95, loc=estimate - bias, scale=se)
        cases.extend(
            [
                ("(fit.normal_interval 0.95).lower", bounds[0]),
                ("(fit.normal_interval 0.95).upper", bounds[1]),
            ]
        )
        suite.run(["", "::methods"], setup, cases)
    vals = np.array([3, 4, -1, 7, 6, 11, 5])
    errors = np.array([1, 0.5, 2.5, 0.1, 3, 1, 3])
    lo, hi = np.quantile((vals - 4) / errors, [0.05, 0.95])
    suite.run(
        ["::resampling"],
        f"my t = studentized_interval 0.9 4 1.25 {vals.tolist()} {errors.tolist()}",
        [("t.lower", 4 - 1.25 * hi), ("t.upper", 4 - 1.25 * lo)],
    )


def sampling_designs(suite):
    x = np.array([1, 9, 4, 7, 5, 8, 13])
    y = np.array([7, 8, 9])
    g = ["x", "y", "y", "x", "one", "x", "y"]
    weights = np.array([0, 1, 2, 0, 5, 0, 2])
    cdf = np.cumsum(weights) / sum(weights)
    reps = 12
    k = len(x)
    setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my g = ["x","y","y","x","one","x","y"]
my weights = {weights.tolist()}
my delta x y = mean x - mean y
my first row = row[0] - row[1] + row[4]
"""
    for call, design in [
        ("bootstrap_two 17 12 delta x y", "independent"),
        ("stratified_bootstrap 17 12 g first x", "stratified"),
        ("weighted_bootstrap 17 12 weights first x", "weighted"),
        ("block_bootstrap 17 12 3 first x", "moving"),
        ("circular_bootstrap 17 12 3 first x", "circular"),
    ]:
        state = 17
        values = []
        cases = []
        for iteration in range(reps):
            if design == "independent":
                state, a = uniform_indices(state, k, k, True)
                state, b = uniform_indices(state, len(y), len(y), True)
                values.append(x[a].mean() - y[b].mean())
                continue
            if design == "stratified":
                ids = np.arange(k)
                for level in dict.fromkeys(g):
                    loc = np.flatnonzero(np.array(g) == level)
                    state, j = uniform_indices(state, len(loc), len(loc), True)
                    ids[loc] = loc[j]
            elif design == "weighted":
                ids = []
                for _ in x:
                    state = state * 16807 % 2147483647
                    ids.append(np.searchsorted(cdf, state / 2147483647))
                if not iteration:
                    cases.append(("(weighted_resample 17 7 weights x).values", x[ids]))
            else:
                wrap = design == "circular"
                state, starts = uniform_indices(state, k if wrap else k - 2, 3, True)
                ids = [(start + j) % k for start in starts for j in range(3)][:k]
                if not iteration:
                    cases.append((f"(block_indices 17 3 7 {str(wrap).lower()}).values", ids))
            draw = x[ids]
            values.append(draw[0] - draw[1] + draw[4])
        cases.extend([("res.seed", state), ("res.values", values)])
        suite.run(["", "::resampling"], setup + f"my res = {call}\n", cases)


def exact_allocations(suite):
    def delta(a, b):
        return a.mean() - b.mean()

    for x, y in [
        ([1, 2, 3], [5, 8, 6]),
        ([1, 1, 4, 7], [2, 4, 4]),
        ([0, 0, 1], [0, 1, 9]),
        ([2, 4, 3, 5], [1]),
        ([2], [1, 7, 6]),
        ([3, 3], [3, 3]),
    ]:
        setup = f"my a = {x}\nmy b = {y}\nmy delta x y = mean x - mean y\n"
        a, b = np.array(x), np.array(y)
        stat = delta(a, b)
        pool = np.r_[a, b]
        arrangements = [
            delta(pool[list(ids)], np.delete(pool, ids))
            for ids in combinations(range(len(pool)), len(a))
        ]
        plans = [("exact_permutation", arrangements, "independent")]
        if len(x) == len(y):
            paired = [
                delta(np.where(bits, b, a), np.where(bits, a, b))
                for bits in product([0, 1], repeat=len(x))
            ]
            plans.append(("exact_swaps", paired, "samples"))
        for call, values, mode in plans:
            n = len(values)
            tolerance = 2e-14 * abs(stat)
            extreme = sum(abs(v) >= abs(stat) - tolerance for v in values)
            # SciPy excludes singleton samples. For those two small
            # designs use the exact rank of the observed allocation.
            if min(len(a), len(b)) == 1:
                ordered = sorted(values)
                left = bisect_right(ordered, stat + tolerance)
                right = n - bisect_left(ordered, stat - tolerance)
                two_sided = min(1, 2 * min(left, right) / n)
            else:
                two_sided = stats.permutation_test(
                    (a, b), delta, permutation_type=mode, n_resamples=np.inf, vectorized=False
                ).pvalue
            suite.run(
                ["", "::resampling"],
                setup + f"my t = {call} {n} delta a b\n",
                [
                    ("t.statistic", stat),
                    ("t.allocations", n),
                    ("t.extreme", extreme),
                    ("t.p_value", extreme / n),
                    ("t.p_less", np.mean(np.array(values) <= stat + tolerance)),
                    ("t.p_greater", np.mean(np.array(values) >= stat - tolerance)),
                    ("t.p_doubled", two_sided),
                ],
            )
    seed = 11
    a, b = np.array([2, 5, 4, 0, 9]), np.array([1, 2, 6, 4, 3])
    stat = delta(a, b)
    extreme = 0
    for _ in range(75):
        seed, bits = uniform_indices(seed, 2, len(a), True)
        value = delta(np.where(bits, b, a), np.where(bits, a, b))
        extreme += abs(value) >= abs(stat) * (1 - 2e-14)
    suite.run(
        ["", "::resampling"],
        f"""
my delta a b = mean a - mean b
my t = permutation_swaps 11 75 delta {a.tolist()} {b.tolist()}
""",
        [("t.seed", seed), ("t.extreme", extreme), ("t.p_value", (1 + extreme) / 76)],
    )


def boot_intervals(suite):
    values = [2, 6, 1, 3, 4, 7, 5, 5, 3, 2, 10, 1]
    draws = f"c({','.join(map(str, values))})"
    expected = suite.r_values(
        [
            f"boot::norm.ci(t0=4,t={draws},conf=c(0.9,0.95))[,2:3]",
        ]
    )
    setup = f"""
my est = {values}
my a = normal_bootstrap_interval 0.9 4 est
my b = normal_bootstrap_interval 0.95 4 est
"""
    suite.run(
        ["::resampling"],
        setup,
        list(zip(["a.lower", "b.lower", "a.upper", "b.upper"], expected, strict=True)),
    )
