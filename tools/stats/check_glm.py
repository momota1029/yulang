"""Generalized linear models. Reference fitted values are on the response scale."""

import numpy as np
from scipy import optimize, special, stats

X = np.arange(8)
Y = np.array([0, 1, 0, 1, 2, 4, 2, 6])
N = np.array([3, 3, 3, 4, 5, 5, 5, 7])
SETUP = f"""
my x = {X[:, None].tolist()}
my y = {Y.tolist()}
my trials = {N.tolist()}
my obs = {N.astype(float).tolist()}
my offsets = {np.log(N).tolist()}
"""
MODULES = ["::glm", "::estimates", "::fitting"]


def glm_checks(suite):
    """Independent scores, profiled likelihoods and exposure rescaling."""
    a = np.column_stack([np.ones(len(Y)), X])
    score = lambda b: a.T @ (Y - N * special.expit(a @ b))
    b = optimize.root(score, [0.0, 0.0], tol=1e-13).x
    p = special.expit(a @ b)
    w = N * p * (1 - p)
    cov = np.linalg.inv((a.T * w) @ a)
    se = np.sqrt(np.diag(cov))
    ll = stats.binom.logpmf(Y, N, p).sum()
    pearson = (Y - N * p) / np.sqrt(w)
    phi = pearson @ pearson / (len(Y) - len(b))
    setup = (
        SETUP
        + """
my fit = binomial_glm 50 x y trials
my z = fit.glm_table 0.95
my q = fit.quasi_table 0.9
my ci = fit.mean_interval 0.95 x
"""
    )
    width = np.sqrt(((a @ cov) * a).sum(axis=1))
    suite.run(
        MODULES,
        setup,
        [
            ("fit.coefficients", b),
            ("fit.fitted", p),
            ("fit.weights", w),
            ("fit.linear", a @ b),
            ("fit.log_likelihood", ll),
            ("aic fit", 4 - 2 * ll),
            ("bic fit", 2 * np.log(len(Y)) - 2 * ll),
            ("fit.vcov", cov),
            ("(fitted_pairs fit).residuals", Y / N - p),
            ("fit.pearson", pearson),
            ("z.stderr", se),
            ("z.p_value", 2 * stats.norm.sf(abs(b / se))),
            ("q.dispersion", phi),
            ("q.stderr", se * np.sqrt(phi)),
            ("q.lower", b - stats.t.ppf(0.95, 6) * se * np.sqrt(phi)),
            ("ci.estimate", p),
            ("ci.link_stderr", width),
            ("ci.lower", special.expit(a @ b - stats.norm.ppf(0.975) * width)),
            ("ci.upper", special.expit(a @ b + stats.norm.ppf(0.975) * width)),
        ],
    )

    def positive_score(beta, power):
        mu = np.exp(a @ beta)
        return a.T @ ((N - mu) / mu**power)

    gamma = optimize.root(positive_score, [1.0, 0.1], args=(1,), tol=1e-13).x
    inverse = optimize.root(positive_score, [1.0, 0.1], args=(2,), tol=1e-13).x
    mu = np.exp(a @ gamma)
    ratio = N / mu
    shape = stats.gamma.fit(ratio, floc=0, method="MLE")[0]
    ll = stats.gamma.logpdf(N, shape, scale=mu / shape).sum()
    means = np.exp(a @ inverse)
    scale = 1 / np.mean((N / means - 1) ** 2 / N)
    ig_ll = stats.invgauss.logpdf(N, means / scale, scale=scale).sum()
    suite.run(
        MODULES,
        SETUP + "\nmy g = gamma_glm 60 x obs\nmy u = inverse_gaussian_glm 60 x obs\n",
        [
            ("g.coefficients", gamma),
            ("g.fitted", mu),
            ("g.log_likelihood", ll),
            ("aic g", 6 - 2 * ll),
            ("u.coefficients", inverse),
            ("u.fitted", means),
            ("u.log_likelihood", ig_ll),
            ("aic u", 6 - 2 * ig_ll),
        ],
        rtol=2e-9,
    )
    rate = Y.sum() / N.sum()
    intercept = np.log(rate)
    eta = intercept + np.log(N)
    mu = N * rate
    width = stats.norm.ppf(0.975) / np.sqrt(Y.sum())
    suite.run(
        MODULES,
        SETUP
        + """
my empty = [[],[],[],[],[],[],[],[]]
my p = poisson_exposure 60 obs empty y
my ci = p.offset_interval 0.95 offsets empty
my s = poisson_offset 60 (offsets.map (\\v -> 800.0+v)) empty y
""",
        [
            ("p.coefficients", [intercept]),
            ("s.coefficients", [intercept - 800]),
            ("s.fitted", mu),
            ("p.predict [[]]", [rate]),
            ("p.predict_link [[]]", [intercept]),
            ("p.predict_exposure obs empty", mu),
            ("p.predict_offset offsets empty", mu),
            ("p.linear", eta),
            ("ci.lower", np.exp(eta - width)),
            ("ci.upper", np.exp(eta + width)),
        ],
    )


def r_glm(suite, packages):
    models = [
        ("binomial_glm 80 x y trials", "cbind(y,n-y)~x", "binomial('logit')"),
        ("binomial_probit 80 x y trials", "cbind(y,n-y)~x", "binomial('probit')"),
        ("binomial_cloglog 80 x y trials", "cbind(y,n-y)~x", "binomial('cloglog')"),
        ("poisson_offset 80 offsets x y", "y~x+offset(log(n))", "poisson()"),
        ("gamma_glm 80 x obs", "n~x", "Gamma('log')"),
        ("inverse_gaussian_glm 80 x obs", "n~x", "inverse.gaussian('log')"),
    ]
    if packages:
        models.append(("negative_binomial_fit 80 2.5 x y", "y~x", "MASS::negative.binomial(2.5)"))
    for call, model, family in models:
        known = family.startswith(("binomial", "poisson", "MASS"))
        disp = "1" if known else "NULL"
        ref = suite.r_values(
            [
                f"""local({{
            x=0:7
            y=c({",".join(map(str, Y))})
            n=c({",".join(map(str, N))})
            m=glm({model}, family={family},control=glm.control(epsilon=1e-14,maxit=80))
            stopifnot(m$converged)
            s=summary(m,dispersion={disp})
            c(coef(m),s$coefficients[,2],s$dispersion,deviance(m),fitted(m),
              residuals(m,"pearson"),residuals(m,"deviance"),logLik(m))
            }})"""
            ]
        )
        cases = [
            ("m.coefficients", ref[:2]),
            ("m.stderr", ref[2:4]),
            ("m.dispersion", ref[4]),
            ("m.deviance", ref[5]),
            ("m.fitted", ref[6:14]),
            ("m.pearson", ref[14:22]),
            ("m.deviance_residuals", ref[22:30]),
        ]
        if known:
            cases.append(("m.log_likelihood", ref[30]))
        suite.run(MODULES, SETUP + f"\nmy m = {call}\n", cases, rtol=3e-7, atol=8e-8)


def statsmodels_glm(suite):
    import statsmodels.api as sm

    rng = np.random.default_rng(1112)
    x = rng.normal(size=(52, 2))
    a = sm.add_constant(x)
    offsets = rng.normal(size=len(x))
    y = rng.poisson(np.exp(a @ [0.4, 0.2, -0.3] + offsets))
    labels = rng.binomial(1, special.expit(a @ [0.2, 0.3, -0.4]))
    test = rng.normal(size=(7, 2))
    setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my labels = {labels.tolist()}
my offset = {offsets.tolist()}
my test = {test.tolist()}
"""
    families = sm.families
    for call, family, binary in [
        ("logit_fit 80 x labels", families.Binomial(), True),
        ("probit_fit 80 x labels", families.Binomial(link=families.links.Probit()), True),
        ("cloglog_fit 80 x labels", families.Binomial(link=families.links.CLogLog()), True),
        ("poisson_offset 80 offset x y", families.Poisson(), False),
        ("negative_binomial_offset 80 4 offset x y", families.NegativeBinomial(alpha=0.25), False),
    ]:
        fit = sm.GLM(
            labels if binary else y, a, family=family, offset=None if binary else offsets
        ).fit(tol=1e-13, tol_criterion="params")
        assert fit.converged
        suite.run(
            MODULES,
            setup + f"\nmy m = {call}\n",
            [
                ("m.coefficients", fit.params),
                ("m.stderr", fit.bse),
                ("m.log_likelihood", fit.llf),
                ("m.deviance", fit.deviance),
                ("m.fitted", fit.fittedvalues),
                ("m.vcov", fit.cov_params()),
                ("m.predict test", fit.predict(sm.add_constant(test))),
            ],
            rtol=1e-8,
            atol=5e-10,
        )
