"""Extra sums of squares, multi-parameter contrasts, and matched responses."""

import json
from itertools import combinations

import numpy as np
from scipy import stats


def fixed_effects(suite):
    rng = np.random.default_rng(433)
    n = 35
    x = rng.normal(size=(n, 4))
    y = x @ np.array([0.8, -1.7, 0, 1.9]) + rng.normal(size=n)
    a = np.column_stack([np.ones(n), x])
    b = np.linalg.lstsq(a, y, rcond=None)[0]
    errors = y - a @ b
    df = n - len(b)
    mse = errors @ errors / df
    cov = mse * np.linalg.inv(a.T @ a)
    c = np.array([[0, 0.5, -1, 0, 1.0], [1, 0, 0, 0.5, 1.0]])
    target = np.array([0.6, 0.1])
    cc = c @ cov @ c.T
    d = c @ b - target
    f = d @ np.linalg.solve(cc, d) / len(c)

    def rss(indices):
        z = a[:, [0, *indices]]
        return np.linalg.lstsq(z, y, rcond=None)[1][0]

    sequential = -np.diff([rss(range(1, j + 1)) for j in [0, 1, 3, 4]])
    partial = np.array([rss(j) for j in [[2, 3, 4], [1, 4], [1, 2, 3]]]) - errors @ errors
    d1 = [1, 2, 1]
    setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my m = x.lm y
my h = m.linear_hypothesis {c.tolist()} {target.tolist()}
my a = x.sequential_anova [1,2,1] y
my p = x.partial_anova [1,2,1] y
my last = {x[:, :3].tolist()}.nested_f_test {x[:, 3:].tolist()} y
"""
    suite.run(
        ["::methods"],
        setup,
        [
            ("h.estimate", c @ b),
            ("h.covariance", cc),
            ("h.statistic", f),
            ("h.p_value", stats.f.sf(f, 2, df)),
            ("last.sum_sq", partial[2]),
            ("a.sum_sq", sequential),
            ("a.mean_sq", sequential / d1),
            ("p.sum_sq", partial),
            ("p.statistic", partial / d1 / mse),
            ("p.p_value", stats.f.sf(partial / d1 / mse, d1, df)),
            ("p.partial_eta_squared", partial / (partial + errors @ errors)),
            ("a.residual_ss", errors @ errors),
            ("a.residual_ms", mse),
        ],
    )


def repeated(suite, use_r):
    rng = np.random.default_rng(332)
    for n, k in [(15, 2), (32, 3), (12, 5), (8, 6)]:
        a = rng.normal(size=(n, k)) * np.geomspace(1, 8, k) + np.arange(k)
        a += rng.normal(size=(n, 1)) * 7
        centered = a - a.mean()
        within = a - a.mean(axis=1, keepdims=True)
        effect = n * np.square(within.mean(axis=0)).sum()
        subjects = k * np.square(centered.mean(axis=1)).sum()
        errors = within - within.mean(axis=0)
        ss = np.square(errors).sum()
        q = k - 1
        f = (n - 1) * effect / ss
        eig = np.linalg.eigvalsh(errors.T @ errors)[1:]
        gg = np.sum(eig) ** 2 / (q * np.sum(eig**2))
        hf = min(1, (n * q * gg - 2) / (q * (n - 1 - q * gg)))
        tests = [stats.ttest_rel(a[:, i], a[:, j]) for i, j in combinations(range(k), 2)]
        raw = np.array([t.pvalue for t in tests])
        order = np.argsort(raw)
        adjusted = np.zeros(len(raw))
        adjusted[order] = np.minimum(
            1, np.maximum.accumulate(raw[order] * np.arange(len(raw), 0, -1))
        )
        setup = f"""
my x = {a.tolist()}
my m = x.repeated_anova
my p = x.paired_comparisons
"""
        cases = [
            ("m.means", a.mean(axis=0)),
            ("m.sum_sq", effect),
            ("m.subject_ss", subjects),
            ("m.residual_ss", ss),
            ("m.statistic", f),
            ("m.p_value", stats.f.sf(f, q, (n - 1) * q)),
            ("m.generalized_eta_squared", effect / np.square(centered).sum()),
            ("m.partial_eta_squared", effect / (effect + ss)),
            ("m.gg.epsilon", gg),
            ("m.hf.epsilon", hf),
            ("m.gg.p_value", stats.f.sf(f, gg * q, gg * q * (n - 1))),
            ("m.hf.p_value", stats.f.sf(f, hf * q, hf * q * (n - 1))),
            ("m.lower_bound.p_value", stats.f.sf(f, 1, n - 1)),
            ("p.statistic", [t.statistic for t in tests]),
            ("p.p_value", raw),
            ("p.adjusted", adjusted),
        ]
        if k > 2:
            setup += "my s = x.mauchly_test\n"
            cases.append(("s.statistic", np.prod(eig / eig.mean())))
            if use_r:
                ref = suite.r_values(
                    [
                        f"""local({{
                    x=matrix(c({",".join(map(str, a.ravel()))}),ncol={k},byrow=TRUE)
                    m=lm(x~1)
                    t=anova(m,X=~1,test="Spherical")
                    s=mauchly.test(m,X=~1)
                    c(unlist(t[1,c(2,5,6,7)]),s$statistic,s$p.value)
                    }})"""
                    ]
                )
                cases.extend(
                    zip(
                        [
                            "m.statistic",
                            "m.p_value",
                            "m.gg.p_value",
                            "m.hf.p_value",
                            "s.statistic",
                            "s.p_value",
                        ],
                        ref,
                    )
                )
        suite.run(["::methods"], setup, cases)


def statsmodels_anova(suite):
    import pandas as pd
    from statsmodels.formula.api import ols
    from statsmodels.stats.anova import anova_lm

    rng = np.random.default_rng(118)
    a, b = (
        np.repeat(["red", "blue", "green"], [17, 12, 13]),
        np.repeat(["a", "b", "a", "b", "a", "b"], [5, 12, 8, 4, 7, 6]),
    )
    x = rng.normal(size=len(a))
    y = (b == "b") * 0.4 + (a == "red") * 0.7 + x * 1.6 + rng.normal(size=len(a))
    df = pd.DataFrame({"a": a, "b": b, "x": x, "y": y})
    m = ols("y ~ C(a, Sum) * C(b, Sum)", df).fit()
    setup = f"""
my a = {json.dumps(a.tolist())}
my b = {json.dumps(b.tolist())}
my x = {x[:, None].tolist()}
my y = {y.tolist()}
my tests = y.two_way_anova a b
my adjusted = x.ancova 0.95 a y
my slopes = x.parallel_slopes a y
"""
    cases = []
    for i, name in enumerate(["type_i", "type_ii", "type_iii"], start=1):
        table = anova_lm(m, typ=i)
        for key, field in [("sum_sq", "sum_sq"), ("statistic", "F"), ("p_value", "PR(>F)")]:
            cases.append((f"tests.{name}.{key}", table[field].to_numpy()[-4:-1]))
    fit = ols("y~x+a", df).fit()
    adjust = fit.get_prediction(pd.DataFrame({"a": pd.unique(a), "x": x.mean()})).summary_frame()
    parallel = ols("y~x*a", df).fit()
    cases.extend(
        [
            ("adjusted.adjusted", adjust["mean"]),
            ("adjusted.stderr", adjust["mean_se"]),
            ("adjusted.lower", adjust["mean_ci_lower"]),
            ("adjusted.upper", adjust["mean_ci_upper"]),
            ("adjusted.test.statistic", fit.compare_f_test(ols("y~x", df).fit())[0]),
            ("slopes.statistic", parallel.compare_f_test(fit)[0]),
        ]
    )
    suite.run(["::methods"], setup, cases)
