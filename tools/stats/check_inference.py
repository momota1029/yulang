"""Tests and intervals, conditional rank counts and right censoring."""

import math

import numpy as np
from scipy import stats


def inference(suite, use_r):
    x = np.array([1.0, 2.0, 4.0, 6.0, 9.0])
    y = np.array([3.0, 4.0, 4.0, 7.0, 6.0])
    z = np.array([6.0, 7.0, 8.0])
    setup = f"my x = {x.tolist()}\nmy y = {y.tolist()}\nmy z = {z.tolist()}\n"
    welch = stats.ttest_ind(x, y, equal_var=False)
    ci = welch.confidence_interval(0.95)
    exact = stats.binomtest(4, 10).proportion_ci()
    wilson = stats.binomtest(4, 10).proportion_ci(method="wilson")
    cases = [
        ("(t_test 3 x).p_value", stats.ttest_1samp(x, 3).pvalue),
        ("(paired_t x y).p_value", stats.ttest_rel(x, y).pvalue),
        ("(welch_t x y).df", welch.df),
        ("(welch_t x y).p_value", welch.pvalue),
        ("(t_interval 0.95: welch_t x y).lower", ci.low),
        ("(t_interval 0.95: welch_t x y).upper", ci.high),
        ("(pooled_t x y).statistic", stats.ttest_ind(x, y).statistic),
        ("cohens_d x y", (x.mean() - y.mean()) / np.sqrt((x.var(ddof=1) + y.var(ddof=1)) / 2)),
        ("(pearson_test x y).p_value", stats.pearsonr(x, y).pvalue),
        ("(anova [x,y,z]).p_value", stats.f_oneway(x, y, z).pvalue),
        ("(pearson_interval 0.95 x y).lower", stats.pearsonr(x, y).confidence_interval().low),
        ("(pearson_interval 0.95 x y).upper", stats.pearsonr(x, y).confidence_interval().high),
        ("(spearman_test x y).p_value", stats.spearmanr(x, y).pvalue),
        ("(welch_anova [x,y,z]).p_value", stats.f_oneway(x, y, z, equal_var=False).pvalue),
        (
            "(friedman [[1,2,3],[3,2,3],[4,3,1],[0,4,5]]).statistic",
            stats.friedmanchisquare([1, 3, 4, 0], [2, 2, 3, 4], [3, 3, 1, 5]).statistic,
        ),
        ("(variance_test x y).p_value", 2 * stats.f.sf(x.var() / y.var(), 4, 4)),
        ("(kruskal_wallis [x,y,z]).p_value", stats.kruskal(x, y, z).pvalue),
        (
            "(mann_whitney x y).p_value",
            stats.mannwhitneyu(x, y, method="asymptotic", use_continuity=False).pvalue,
        ),
        ("(signed_rank x y).p_value", stats.wilcoxon(x, y, method="asymptotic").pvalue),
        ("(fisher_exact 1 9 11 3).p_value", stats.fisher_exact([[1, 9], [11, 3]]).pvalue),
        (
            "(chi_square [[10,4,6],[3,8,2]]).p_value",
            stats.chi2_contingency([[10, 4, 6], [3, 8, 2]], correction=False).pvalue,
        ),
        ("(goodness_of_fit [8,10,12] [10,10,10]).p_value", stats.chisquare([8, 10, 12]).pvalue),
        ("(wilson_interval 0.95 4 10).lower", wilson.low),
        ("(binomial_interval 0.95 4 10).upper", exact.high),
        ("(binomial_interval 0.95 0 6).upper", stats.binomtest(0, 6).proportion_ci().high),
        (
            "(proportion_test 4 10 7 11).p_value",
            stats.chi2_contingency([[4, 6], [7, 4]], correction=False).pvalue,
        ),
    ]
    if use_r:
        expr = "oneway.test(c(1,2,4,6,9,3,4,4,7,6,6,7,8)~factor(rep(1:3,c(5,5,3))))"
        cases.append(("(welch_anova [x,y,z]).df2", suite.r_values([f"{expr}$parameter[2]"])[0]))
    suite.run(["::infer"], setup, cases)
    for p in [0.1, 0.35, 0.5, 0.8]:
        suite.run(
            ["::infer"],
            "",
            [
                (f"(binomial_test {p} {i} 12).p_value", stats.binomtest(i, 12, p).pvalue)
                for i in range(13)
            ],
        )
    ps = [0.01, 0.2, 0.14, 0.08, 0.01, 0.03, 0.9, 1.0, 0.0]
    cases = [
        (f"benjamini_hochberg {ps}", stats.false_discovery_control(ps)),
        (f"benjamini_yekutieli {ps}", stats.false_discovery_control(ps, method="by")),
    ]
    if use_r:
        for name in ["bonferroni", "holm", "hochberg", "BH", "BY"]:
            fun = {"BH": "benjamini_hochberg", "BY": "benjamini_yekutieli"}.get(name, name)
            expr = f"p.adjust(c({','.join(map(str, ps))}),'{name}')"
            cases.append((f"{fun} {ps}", suite.r_values([expr])))
    suite.run(["::adjust"], "", cases)


def exact_tests(suite):
    # Enumerate all allocations independently of the Yulang recurrences.
    # Group examples by attainable statistic to cover every distinct tail.
    from itertools import combinations, product

    for m, n in [(1, 1), (1, 5), (2, 4), (4, 3), (4, 4), (5, 6), (7, 5)]:
        u_values, gaps = [], []
        by_u, by_gap = {}, {}
        for a in combinations(range(m + n), m):
            b = [i for i in range(m + n) if i not in a]
            u = sum(value - i for i, value in enumerate(a))
            gap = max(
                abs(n * sum(j <= i for j in a) - m * sum(j <= i for j in b)) for i in range(m + n)
            )
            u_values.append(min(u, m * n - u))
            gaps.append(gap)
            by_u[u] = (list(a), b)
            by_gap[gap] = (list(a), b)
        cases = []
        for u, (x, y) in by_u.items():
            p = np.mean(np.array(u_values) <= min(u, m * n - u))
            expr = f"(mann_whitney_exact {x} {y})"
            cases.extend([(expr + ".statistic", u), (expr + ".p_value", p)])
        for gap, (x, y) in by_gap.items():
            p = np.mean(np.array(gaps) >= gap)
            expr = f"(ks_two_sample {x} {y})"
            cases.extend([(expr + ".statistic", gap / (m * n)), (expr + ".p_value", p)])
        suite.run(["::exact"], "", cases, atol=0)
    for values in [[0], [1], [1, 1, 2, 2, 3, 4, 5], [0, 1, 1, 2, 3, 3, 3, 6], list(range(1, 9))]:
        x = np.array(values)
        ranks = stats.rankdata(x[x != 0])
        examples, null = {}, []
        for signs in product([1, -1], repeat=len(ranks)):
            d = x.copy()
            d[d != 0] *= np.array(signs, dtype=int)
            plus = sum(r for r, s in zip(ranks, signs) if s == 1)
            w = min(plus, sum(ranks) - plus)
            null.append(w)
            examples[w] = d.tolist()
        cases = []
        for w, d in examples.items():
            expr = f"(signed_rank_exact {d} {[0] * len(x)})"
            cases.extend(
                [(expr + ".statistic", w), (expr + ".p_value", np.mean(np.array(null) <= w))]
            )
        suite.run(["::exact"], "", cases, atol=0)
    # Extreme tails still use integer combinatorics before conversion.
    x, y = list(range(45)), list(range(45, 100))
    suite.run(
        ["::exact"],
        "",
        [
            (f"(mann_whitney_exact {x} {y}).p_value", 2 / math.comb(100, 45)),
            (f"(ks_two_sample {y} {x}).p_value", 2 / math.comb(100, 45)),
            (f"(signed_rank_exact {x} {[0] * 45}).p_value", 2.0**-43),
        ],
        atol=0,
    )


def dispersion_and_signs(suite):
    x = np.array([1.0, 2.0, 4.0, 6.0, 9.0])
    y = np.array([3.0, 4.0, 4.0, 7.0, 6.0])
    setup = f"my x = {x.tolist()}\nmy y = {y.tolist()}\n"
    suite.run(
        ["::infer"],
        setup,
        [
            ("(levene [x,y]).p_value", stats.levene(x, y).pvalue),
            ("(bartlett [x,y]).p_value", stats.bartlett(x, y).pvalue),
            ("(jarque_bera x).statistic", stats.jarque_bera(x).statistic),
            ("mcnemar 6 12", stats.binomtest(6, 18).pvalue),
            ("(sign_test x y).p_value", stats.binomtest(1, 4).pvalue),
        ],
    )


def survival(suite):
    a = stats.CensoredData(uncensored=[1, 2, 5, 5], right=[2, 3])
    b = stats.CensoredData(uncensored=[2, 3, 6], right=[3, 5])
    curve = stats.ecdf(a).sf
    setup = """my t = [1,2,2,3,5,5]
my e = [true,true,false,false,true,true]
my curve = kaplan_meier t e
my test = logrank t e [2,3,3,5,6] [true,false,true,false,true]
"""
    suite.run(
        ["::survival"],
        setup,
        [
            ("curve.times", curve.quantiles),
            ("curve.survival", curve.probabilities),
            ("curve.risk", [6, 5, 3, 2]),
            ("curve.events", [1, 1, 0, 2]),
            ("curve.nelson_aalen", np.cumsum([1 / 6, 1 / 5, 0.0, 1.0])),
            ("survival_at curve 2", curve.evaluate(2)),
            ("test.statistic", stats.logrank(a, b).statistic),
            ("test.p_value", stats.logrank(a, b).pvalue),
        ],
    )
