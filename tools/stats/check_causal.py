"""Binary treatment contrasts and two-period difference in differences."""

import numpy as np
from scipy import optimize, special, stats


def sample():
    rng = np.random.default_rng(472)
    x = rng.normal(size=(72, 3))
    d = rng.binomial(1, special.expit(0.25 + x @ [0.2, 0.5, -0.6]))
    y = 2 + 0.8 * x[:, 2] + d * (2 - x[:, 1]) + rng.normal(size=len(x))
    return x, d, y


def setup(x, d, y):
    return f"my x = {x.tolist()}\nmy d = {d.tolist()}\nmy y = {y.tolist()}\n"


def propensity(x, d, new):
    def score(beta):
        return x.T @ (special.expit(x @ beta) - d)

    result = optimize.root(score, np.zeros(x.shape[1]), tol=1e-12)
    np.testing.assert_allclose(score(result.x), 0, atol=3e-12)
    return special.expit(new @ result.x)


def treatment_contrasts(suite):
    x, d, y = sample()
    n = len(y)
    design = np.column_stack([np.ones(n), x])
    e = propensity(design, d, design)
    treated = d == 1
    control = ~treated
    q = np.where(treated, e, 1 - e)
    weights = {
        "ate": 1 / q,
        "att": e / q,
        "atc": (1 - e) / q,
        "overlap": e * (1 - e) / q,
        "matching": np.minimum(e, 1 - e) / q,
        "stabilized": np.where(treated, d.mean(), 1 - d.mean()) / q,
    }
    source = setup(x, d, y) + "my p = propensity_scores 80 x d\n"
    cases = [("p", e), ("propensity_support 0.25 p", np.where((e >= 0.25) & (e <= 0.75))[0])]
    for name, w in weights.items():
        cases.append((f"{name}_weights d p", w))
        cases.append((f"weight_ess ({name}_weights d p)", w.sum() ** 2 / (w @ w)))
        if name in ("ate", "att", "atc"):
            call = f"ipw_{name} d p y"
        elif name == "overlap":
            call = "overlap_effect d p y"
        else:
            call = f"weighted_effect ({name}_weights d p) d y"
        source += f"my result_{name} = {call}\n"
        one = w * d / (w @ d)
        zero = w * (1 - d) / (w @ (1 - d))
        a, b = one @ y, zero @ y
        influence = n * (one * (y - a) - zero * (y - b))
        cases.extend(effect_checks(f"result_{name}", a, b, influence))
    suite.run(["::causal"], source, cases, atol=3e-11)

    w = weights["ate"]
    w1, w0 = w[treated], w[control]
    a = np.average(x[treated], weights=w1, axis=0)
    b = np.average(x[control], weights=w0, axis=0)
    delta = x[treated].mean(axis=0) - x[control].mean(axis=0)
    scale = np.sqrt((x[treated].var(axis=0, ddof=1) + x[control].var(axis=0, ddof=1)) / 2)
    suite.run(
        ["::causal"],
        source + "my t = balance_table (ate_weights d p) x d\n",
        [
            ("t.difference", delta),
            ("t.adjusted", a - b),
            ("t.weighted_treated", a),
            ("t.weighted_control", b),
            ("t.scale", scale),
            ("t.smd", delta / scale),
            ("t.weighted_smd", (a - b) / scale),
            ("t.treated_ess", w1.sum() ** 2 / (w1 @ w1)),
            ("t.control_ess", w0.sum() ** 2 / (w0 @ w0)),
            ("(balance_table (overlap_weights d p) x d).adjusted", np.zeros(3)),
        ],
        atol=2e-11,
    )
    held_out(suite, x, d, y, design)
    did_cases(suite)


def effect_checks(name, a, b, influence):
    se = np.linalg.norm(influence) / len(influence)
    width = stats.norm.ppf(0.975) * se
    return [
        (f"{name}.estimate", a - b),
        (f"{name}.treated_mean", a),
        (f"{name}.control_mean", b),
        (f"{name}.influence", influence),
        (f"{name}.stderr", se),
        (f"({name}.interval 0.95).lower", (a - b) - width),
        (f"(effect_interval 0.95 {name}).upper", (a - b) + width),
    ]


def held_out(suite, x, d, y, design):
    ids = np.arange(len(d)) % 3
    ps, a, b = np.empty((3, len(d)))
    for k in range(3):
        train, test = ids != k, ids == k
        ps[test] = propensity(design[train], d[train], design[test])
        for arm, out in enumerate((b, a)):
            subset = train & (d == arm)
            beta = np.linalg.lstsq(design[subset], y[subset], rcond=None)[0]
            out[test] = design[test] @ beta
    u = a + d * (y - a) / ps
    v = b + (1 - d) * (y - b) / (1 - ps)
    cases = [
        ("fit.propensity", ps),
        ("fit.treated", a),
        ("fit.control", b),
        ("regression_ate fit.treated fit.control", (a - b).mean()),
        ("adjusted.effects", u - v),
    ]
    cases.extend(effect_checks("fit.ate", u.mean(), v.mean(), u - v - (u - v).mean()))
    # Reweight both potential outcomes to the target group, including
    # the contribution of the denominator to the influence function.
    for name, target, tilt in (("att", d, ps), ("atc", 1 - d, 1 - ps)):
        one = target * a + d * tilt / ps * (y - a)
        zero = target * b + (1 - d) * tilt / (1 - ps) * (y - b)
        mu1, mu0 = one.sum() / target.sum(), zero.sum() / target.sum()
        influence = (one - zero - target * (mu1 - mu0)) / target.mean()
        cases.extend(effect_checks(f"fit.{name}", mu1, mu0, influence))
    suite.run(
        ["::causal"],
        setup(x, d, y)
        + f"""
my fit = crossfit_aipw 80 {ids.tolist()} x d y
my adjusted = augmented_outcomes d fit.propensity fit.treated fit.control y
""",
        cases,
        atol=5e-11,
    )


def did_cases(suite):
    rng = np.random.default_rng(78)
    d = rng.integers(0, 2, 70)
    post = rng.integers(0, 2, len(d))
    baseline = rng.normal(15, 7, len(d))
    y = baseline + rng.normal(0, 1 + d, len(d)) + d * (1 + 3 * post)
    change = y - baseline
    panel = stats.ttest_ind(change[d == 1], change[d == 0], equal_var=False)
    ci = panel.confidence_interval(0.9)
    cells = [y[(d == a) & (post == b)] for a in (0, 1) for b in (0, 1)]
    components = np.array([np.var(cell, ddof=1) / len(cell) for cell in cells])
    df = components.sum() ** 2 / (components**2 / (np.array(list(map(len, cells))) - 1)).sum()
    design = np.column_stack([np.ones(len(y)), d, post, d * post])
    coef = np.linalg.lstsq(design, y, rcond=None)[0]
    # HC2 in a saturated four-cell model.
    q = np.linalg.pinv(design)
    leverage = np.diag(design @ q)
    se = np.linalg.norm(q[3] * (y - design @ coef) / np.sqrt(1 - leverage))
    suite.run(
        ["::causal"],
        f"""
my d = {d.tolist()}
my y = {y.tolist()}
my panel = difference_in_differences d {baseline.tolist()} y
my repeated = repeated_did d {post.tolist()} y
""",
        [
            ("panel.test.statistic", panel.statistic),
            ("panel.test.p_value", panel.pvalue),
            ("panel.test.df", panel.df),
            ("(panel.interval 0.9).lower", ci.low),
            ("(panel.interval 0.9).upper", ci.high),
            ("repeated.estimate", coef[3]),
            ("repeated.stderr", se),
            ("(did_test repeated).df", df),
            ("repeated.test.p_value", 2 * stats.t.sf(abs(coef[3] / se), df)),
        ],
    )


def statsmodels_treatment(suite):
    import statsmodels.api as sm
    from statsmodels.treatment.treatment_effects import TreatmentEffect

    x, d, y = sample()
    design = sm.add_constant(x)
    ps = sm.Logit(d, design).fit(disp=0)
    te = TreatmentEffect(sm.OLS(y, design), d, results_select=ps)
    cases = []
    for group, func in (("all", "ipw_ate"), (1, "ipw_att"), (0, "ipw_atc")):
        ate, mu0, mu1 = te.ipw(return_results=False, effect_group=group)
        cases.extend(
            [
                (f"({func} d p y).estimate", ate),
                (f"({func} d p y).treated_mean", mu1),
                (f"({func} d p y).control_mean", mu0),
            ]
        )
    a = sm.OLS(y[d == 1], design[d == 1]).fit().predict(design)
    b = sm.OLS(y[d == 0], design[d == 0]).fit().predict(design)
    ate, mu0, mu1 = te.aipw(return_results=False)
    cases.extend(
        [
            ("regression_ate a b", te.ra(return_results=False)[0]),
            ("result.estimate", ate),
            ("result.treated_mean", mu1),
            ("result.control_mean", mu0),
        ]
    )
    suite.run(
        ["::causal"],
        setup(x, d, y)
        + f"""
my p = propensity_scores 80 x d
my a = {a.tolist()}
my b = {b.tolist()}
my result = aipw_ate d p a b y
""",
        cases,
    )
