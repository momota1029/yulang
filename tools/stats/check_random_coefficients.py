"""Random intercept and slope via dense marginal GLS, statsmodels and R nlme."""

import numpy as np
from scipy import optimize, stats


def observations(seed=100):
    rng = np.random.default_rng(seed)
    sizes = [1, 2, 5, 3, 4, 6, 3, 4, 5, 3]
    ids = np.repeat(np.arange(len(sizes)), sizes)
    n = len(ids)
    z = np.hstack([np.arange(k) for k in sizes]).astype(float) - 1.75
    x = np.column_stack([np.ones(n), z, rng.normal(size=n)])
    random = np.array([[1.5, 0.0], [0.35, 0.7]]) @ rng.normal(size=(2, len(sizes)))
    y = x @ [0.5, -1.25, 2.0] + random[0, ids] + z * random[1, ids] + rng.normal(size=n) * 0.5
    perm = rng.permutation(n)
    return x[perm], y[perm], z[perm], ids[perm]


def design(z, ids, k):
    return (np.eye(k)[ids, :, None] * np.column_stack([np.ones(len(ids)), z])[:, None, :]).reshape(
        len(ids), -1
    )


def dense_fit(x, y, z, ids, restricted, independent):
    n, p = x.shape
    k = len(set(ids))
    df = n - p if restricted else n
    a = design(z, ids, k)

    def profile(theta, full=False):
        factor = np.diag(theta) if independent else np.array([[theta[0], 0.0], theta[1:]])
        d = factor @ factor.T
        omega = np.kron(np.eye(k), d)
        v = np.eye(n) + a @ omega @ a.T
        precision = np.linalg.inv(v)
        gram = x.T @ precision @ x
        cov = np.linalg.inv(gram)
        project = precision - precision @ x @ cov @ x.T @ precision
        b = cov @ x.T @ precision @ y
        resid = y - x @ b
        var = resid @ precision @ resid / df
        ll = df * (np.log(2 * np.pi * var) + 1) + np.linalg.slogdet(v)[1]
        if restricted:
            ll += np.linalg.slogdet(gram)[1]
        if full:
            return -0.5 * ll, b, cov * var, precision, omega, var
        score = (project if restricted else precision) - np.outer(
            precision @ resid, precision @ resid
        ) / var
        summed = np.einsum("iaib->ab", (a.T @ score @ a).reshape(k, 2, k, 2)) @ factor
        return 0.5 * ll, np.diag(summed) if independent else summed[np.tril_indices(2)]

    fit = optimize.minimize(
        profile, [1, 1] if independent else [1, 0.25, 1], method="BFGS", jac=True, tol=1e-10
    )
    assert np.linalg.norm(fit.jac) < 2e-5, fit
    return profile(fit.x, True)


def setup(x, y, z, ids, restricted, independent):
    method = "independent_intercept_slope" if independent else "random_intercept_slope"
    method += "" if restricted else "_ml"
    return f"""
my x = {x[:, 1:].tolist()}
my y = {y.tolist()}
my z = {z.tolist()}
my ids = {(ids * 101 - 300).tolist()}
my m = x.{method} ids z y
"""


def random_pair_checks(suite):
    for seed in [100, 101]:
        x, y, z, ids = observations(seed)
        n, p = x.shape
        seen = list(dict.fromkeys(ids))
        k = len(seen)
        a = design(z, ids, k)
        xnew = np.array([[1, 0.2, 0.1], [1, 2.0, 1.5], [1, -1.0, 0.5]])
        znew = np.array([-0.5, 1.5, 2.0])
        anew = design(znew, np.array([0, 4, 0]), k)
        anew[-1] = 0
        for restricted in [False, True]:
            for independent in [False, True]:
                ll, b, cov, inv, omega, var = dense_fit(x, y, z, ids, restricted, independent)
                d = omega[:2, :2]
                random = omega @ a.T @ inv @ (y - x @ b)
                cond = var * (omega - omega @ a.T @ inv @ a @ omega)
                fixed = x @ b
                cross = anew @ omega @ a.T
                adjusted = xnew - cross @ inv @ x
                pred = xnew @ b + cross @ inv @ (y - fixed)
                design_new = np.column_stack([np.ones(3), znew])
                prediction = var * (
                    np.eye(3) + design_new @ d @ design_new.T - cross @ inv @ cross.T
                )
                se = np.sqrt(np.diag(prediction + adjusted @ cov @ adjusted.T))
                j = 2 * seen[0]
                program = (
                    setup(x, y, z, ids, restricted, independent)
                    + f"""
my test = {xnew[:, 1:].tolist()}
my w = {znew.tolist()}
my new_ids = [-300,104,8000]
my ci = m.random_interval 0.9 new_ids w test
my means = m.mean_interval 0.9 test
"""
                )
                count = p + (3 if independent else 4)
                suite.run(
                    ["::methods"],
                    program,
                    [
                        ("if m.converged: 1 else: 0", 1),
                        ("if m.singular: 1 else: 0", 0),
                        ("m.levels", np.array(seen) * 101 - 300),
                        ("m.coefficients", b),
                        ("m.estimates.stderr", np.sqrt(np.diag(cov))),
                        ("m.vcov", cov),
                        ("m.random_covariance", var * d),
                        ("m.sigma", np.sqrt(var)),
                        ("m.log_likelihood", ll),
                        ("m.aic", 2 * count - 2 * ll),
                        ("m.bic", np.log(n - p if restricted else n) * count - 2 * ll),
                        ("m.random", random.reshape(k, 2)[seen]),
                        ("m.conditional_covariance 0", cond[j : j + 2, j : j + 2]),
                        ("m.population", fixed),
                        ("m.fitted", fixed + a @ random),
                        ("m.fitted_pairs.residuals", y - fixed - a @ random),
                        ("m.predict test", xnew @ b),
                        ("means.stderr", np.sqrt(np.diag(xnew @ cov @ xnew.T))),
                        ("m.predict_random new_ids w test", pred),
                        ("ci.estimate", pred),
                        ("ci.stderr", se),
                        ("ci.lower", pred - stats.norm.ppf(0.95) * se),
                        ("ci.upper", pred + stats.norm.ppf(0.95) * se),
                    ],
                    atol=3e-6,
                    rtol=3e-6,
                )
    # Large translations, small units and training data in arbitrary order.
    for scale, offset in [(1.0, 1e10), (1e-9, 0.0)]:
        ll, b, cov, inv, omega, var = dense_fit(x, y, z, ids, True, False)
        fitted = x @ b + a @ omega @ a.T @ inv @ (y - x @ b)
        suite.run(
            ["::methods"],
            setup(x, y, z * scale + offset, ids, True, False),
            [
                ("m.coefficients", b),
                ("m.fitted", fitted),
                ("m.log_likelihood", ll),
                ("m.predict_random ids z x", fitted),
            ],
            atol=2e-6,
            rtol=2e-6,
        )


def statsmodels_random_pairs(suite):
    from statsmodels.regression.mixed_linear_model import MixedLM

    x, y, z, ids = observations()
    a = np.column_stack([np.ones(len(y)), z])
    seen = list(dict.fromkeys(ids))
    for restricted in [False, True]:
        ref = MixedLM(y, x, groups=ids, exog_re=a).fit(reml=restricted, method="bfgs", gtol=1e-7)
        assert ref.converged
        suite.run(
            ["::methods"],
            setup(x, y, z, ids, restricted, False),
            [
                ("m.coefficients", ref.fe_params),
                ("m.log_likelihood", ref.llf),
                ("m.random_covariance", ref.cov_re),
                ("m.sigma", np.sqrt(ref.scale)),
                ("m.random", [ref.random_effects[key].to_numpy() for key in seen]),
                ("m.conditional_covariance 0", ref.random_effects_cov[seen[0]]),
                ("m.fitted", ref.fittedvalues),
            ],
            atol=1e-5,
            rtol=3e-5,
        )


def r_random_pairs(suite):
    # Real repeated measurements. Center at age 11 before fitting the diagonal model.
    raw = suite.r_values(["with(nlme::Orthodont,c(age-11,distance,as.integer(Subject)))"])
    z, y, ids = np.array(raw).reshape(3, -1)
    ids = ids.astype(int) - 1
    x = np.column_stack([np.ones(len(z)), z])
    seen = list(dict.fromkeys(ids))
    for restricted in [False, True]:
        for independent in [False, True]:
            block = "pdDiag(~t)" if independent else "pdSymm(~t)"
            values = suite.r_values(
                [
                    f"""local({{
                library(nlme)
                d=data.frame(Orthodont,t=Orthodont$age-11)
                m=lme(distance~t,d,random=list(Subject={block}),
                  method="{"REML" if restricted else "ML"}",
                  control=lmeControl(msMaxIter=300,tolerance=1e-11,msTol=1e-11,opt="optim"))
                c(fixef(m),vcov(m),m$sigma,logLik(m),getVarCov(m),as.matrix(ranef(m)),fitted(m))
            }})"""
                ]
            )
            r = np.array(values)
            suite.run(
                ["::methods"],
                setup(x, y, z, ids, restricted, independent),
                [
                    ("if m.converged: 1 else: 0", 1),
                    ("m.coefficients", r[:2]),
                    ("m.vcov", r[2:6].reshape(2, 2)),
                    ("m.sigma", r[6]),
                    ("m.log_likelihood", r[7]),
                    ("m.random_covariance", r[8:12].reshape(2, 2)),
                    ("m.random", r[12 : -len(y)].reshape(2, -1).T[seen]),
                    ("m.fitted", r[-len(y) :]),
                ],
                atol=2e-4,
                rtol=1e-4,
            )
