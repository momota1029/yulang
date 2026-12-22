"""Contrast direction, multiplicity, count intervals and inference."""

from itertools import combinations

import numpy as np
from scipy import special, stats


def effects(suite, use_r, use_statsmodels):
    x = np.array([1, 4, 7, 9, 4, 12, 18, 3, 2], dtype=float)
    y = np.array([5, 6, 8, 10, 4, 7, 3, 5, 8], dtype=float)
    table = np.array([[1, 2, 3], [3, 1, 4], [5, 7, 2], [8, 9, 11]])
    setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my t = {table.tolist()}
my z = contingency_residuals t
my r = tost (-2) 3: welch_t x y
my a = anova_effects [x,y]
my v = variance_interval 0.95 x
my ratio = variance_ratio_interval 0.95 x y
"""
    n = len(x)
    df = 2 * n - 2
    xvar, yvar = x.var(ddof=1), y.var(ddof=1)
    pooled = (xvar + yvar) / 2
    j = special.gamma(df / 2) / (np.sqrt(df / 2) * special.gamma((df - 1) / 2))
    expected = stats.contingency.expected_freq(table)
    pearson = (table - expected) / np.sqrt(expected)
    row = table.sum(axis=1, keepdims=True) / table.sum()
    col = table.sum(axis=0, keepdims=True) / table.sum()
    bss = n * (x.mean() - y.mean()) ** 2 / 2
    tss = np.var(np.r_[x, y]) * 2 * n
    diffs = np.sign(x[:, None] - y[None, :])
    cases = [
        ("hedges_g x y", j * (x.mean() - y.mean()) / np.sqrt(pooled)),
        ("cohens_dz x y", (x - y).mean() / (x - y).std(ddof=1)),
        ("cliffs_delta x y", diffs.mean()),
        ("cliffs_delta [3,3] [3,3,3]", 0),
        ("a.eta_squared", bss / tss),
        ("a.omega_squared", (bss - pooled) / (tss + pooled)),
        ("cramers_v t", stats.contingency.association(table)),
        ("z.expected", expected),
        ("z.residuals", pearson),
        ("z.standardized", pearson / np.sqrt((1 - row) * (1 - col))),
        ("v.lower", xvar * (n - 1) / stats.chi2.isf(0.025, n - 1)),
        ("v.upper", xvar * (n - 1) / stats.chi2.ppf(0.025, n - 1)),
        ("ratio.lower", xvar / yvar / stats.f.isf(0.025, n - 1, n - 1)),
        ("ratio.upper", xvar / yvar / stats.f.ppf(0.025, n - 1, n - 1)),
    ]
    if use_statsmodels:
        from statsmodels.stats.weightstats import ttost_ind

        p, lo, hi = ttost_ind(x, y, -2, 3, usevar="unequal")
        cases.extend([("r.p_value", p), ("r.p_lower", lo[1]), ("r.p_upper", hi[1])])
    if use_r:
        code = f"var.test(c{tuple(x.tolist())},c{tuple(y.tolist())})$conf.int"
        cases.append(("[ratio.lower,ratio.upper]", suite.r_values([code])))
    suite.run(["::effects", "::infer"], setup, cases)


def intervals(suite, use_r, use_statsmodels):
    setup, cases = [], []
    for i, (a, n, b, m) in enumerate([(5, 15, 17, 26), (1, 128, 6, 31), (43, 87, 21, 35)]):
        args = f"0.95 {a} {n} {b} {m}"
        risk = stats.contingency.relative_risk(a, n, b, m)
        odds = stats.contingency.odds_ratio([[a, n - a], [b, m - b]], kind="sample")
        setup.extend(
            [f"my r{i} = risk_ratio_interval {args}", f"my o{i} = odds_ratio_interval {args}"]
        )
        cases.extend(
            [
                (f"r{i}.estimate", risk.relative_risk),
                (f"[r{i}.lower,r{i}.upper]", risk.confidence_interval()),
                (f"o{i}.estimate", odds.statistic),
                (f"[o{i}.lower,o{i}.upper]", odds.confidence_interval()),
            ]
        )
    if use_statsmodels:
        from statsmodels.stats.proportion import confint_proportions_2indep

        for i, (a, n, b, m) in enumerate(
            [(5, 15, 17, 26), (0, 10, 8, 8), (0, 17, 0, 12), (3, 61, 7, 45)]
        ):
            setup.append(f"my d{i} = proportion_difference_interval 0.95 {a} {n} {b} {m}")
            ci = confint_proportions_2indep(a, n, b, m, method="newcomb", compare="diff")
            cases.append((f"[d{i}.lower,d{i}.upper]", ci))
    for i, (count, t) in enumerate([(0, 1), (1, 15), (37, 2.5), (175, 8)]):
        setup.append(f"my p{i} = poisson_interval 0.95 {count} {t}")
        expected = [
            stats.gamma.ppf(0.025, count) / t if count else 0,
            stats.gamma.isf(0.025, count + 1) / t,
        ]
        expr = f"[p{i}.lower,p{i}.upper]"
        cases.append((expr, expected))
        if use_r:
            cases.append((expr, suite.r_values([f"poisson.test({count},{t})$conf.int"])))
    suite.run(["::effects"], "\n".join(setup), cases)


def comparisons(suite, use_r, use_statsmodels):
    groups = [[3, 5, 6, 5, 8], [5, 7, 7, 12, 12, 15], [15, 18, 19, 21], [1, 2, 4, 4, 6, 7]]
    pairs = list(combinations(range(len(groups)), 2))
    x = np.concatenate(groups)
    n = np.array([len(g) for g in groups])
    mu = np.array([np.mean(g) for g in groups])
    mse = sum(np.var(g) * len(g) for g in groups) / (len(x) - len(groups))
    # This explicit tie correction is independent of the sample-variance implementation.
    ranks = stats.rankdata(x)
    mean_rank = np.array([r.mean() for r in np.split(ranks, n.cumsum()[:-1])])
    spread = stats.tiecorrect(ranks) * len(x) * (len(x) + 1) / 12
    i, j = np.array(pairs).T
    t = (mu[i] - mu[j]) / np.sqrt(mse * (1 / n[i] + 1 / n[j]))
    z = (mean_rank[i] - mean_rank[j]) / np.sqrt(spread * (1 / n[i] + 1 / n[j]))
    welch = [stats.ttest_ind(groups[a], groups[b], equal_var=False) for a, b in pairs]
    u = [
        stats.mannwhitneyu(groups[a], groups[b], use_continuity=False, method="asymptotic")
        for a, b in pairs
    ]
    setup = f"""
my groups = {groups}
my t = pairwise_common_t groups
my w = pairwise welch_t groups
my u = pairwise_mann_whitney groups
my d = dunn_test groups
"""
    cases = [
        ("t.first", i),
        ("t.second", j),
        ("t.estimate", mu[i] - mu[j]),
        ("t.statistic", t),
        ("t.p_value", 2 * stats.t.sf(abs(t), len(x) - len(groups))),
        ("w.statistic", [v.statistic for v in welch]),
        ("w.p_value", [v.pvalue for v in welch]),
        ("u.statistic", [v.statistic for v in u]),
        ("u.p_value", [v.pvalue for v in u]),
        ("d.estimate", mean_rank[i] - mean_rank[j]),
        ("d.statistic", z),
        ("d.p_value", 2 * stats.norm.sf(abs(z))),
    ]
    if use_r:
        values = ",".join(str(v) for v in x)
        expr = f"pairwise.t.test(c({values}),rep(1:4,c{tuple(n.tolist())}),p.adjust.method='holm')"
        cases.append(("holm t.p_value", suite.r_values([f"na.omit(c({expr}$p.value))"])))
    suite.run(["::posthoc", "::adjust", "::infer"], setup, cases)
    rng = np.random.default_rng(871)
    setup, cases = [], []
    for k in (1, 2, 3, 6, 19, 31):
        p = np.round(rng.uniform(0, 0.23, size=k), 2)
        if k == 31:
            p[:4] = [0, 1, 1e-16, 0.99]
        setup.append(f"my p{k} = {p.tolist()}")
        if use_r:
            cases.append(
                (f"hommel p{k}", suite.r_values([f"p.adjust(c({','.join(map(str, p))}),'hommel')"]))
            )
        if use_statsmodels:
            from statsmodels.stats.multitest import multipletests

            for method in ("sidak", "holm-sidak", "hommel"):
                with np.errstate(divide="ignore"):
                    adjusted = multipletests(p, method=method)[1]
                cases.append((f"{method.replace('-', '_')} p{k}", adjusted))
    cases.extend([("sidak [1e-22,0.0]", [2e-22, 0]), ("hommel []", [])])
    suite.run(["::adjust"], "\n".join(setup), cases, atol=1e-27)
