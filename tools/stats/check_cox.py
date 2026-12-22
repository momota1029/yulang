"""Dense positive-definite systems and proportional hazards models."""

import numpy as np
from scipy import linalg, stats


def matrices(suite):
    rng = np.random.default_rng(219)
    for p in [1, 2, 5]:
        x = rng.normal(size=(p + 4, p))
        y = rng.normal(size=(p, 3))
        b = rng.normal(size=p)
        w = rng.uniform(size=len(x))
        w[0] = 0
        a = x.T @ x
        lower = np.linalg.cholesky(a)
        solution = linalg.cho_solve((lower, True), b)
        inv = np.linalg.inv(a)
        mu = x.mean(axis=0)
        setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my b = {b.tolist()}
my a = {a.tolist()}
my f = a.factor_spd
"""
        suite.run(
            ["::methods"],
            setup,
            [
                ("x.matvec b", x @ b),
                ("x.matmul y", x @ y),
                ("x.crossprod", a),
                ("x.tcrossprod", x @ x.T),
                (f"x.weighted_crossprod {w.tolist()}", x.T @ np.diag(w) @ x),
                ("f.lower", lower),
                ("f.logdet", np.linalg.slogdet(a)[1]),
                ("f.whiten b", linalg.solve_triangular(lower, b, lower=True)),
                ("f.solve b", solution),
                ("f.quadratic b", b @ solution),
                ("f.inverse", inv),
                ("a.matmul f.inverse", np.eye(p)),
                (f"x.mahalanobis {mu.tolist()} a", np.einsum("ij,jk,ik->i", x - mu, inv, x - mu)),
            ],
        )
    suite.run(
        ["::matrix"],
        """
my a = [[4e-200,1],[1,9e200]]
my f = factor_spd a
""",
        [
            ("f.logdet", np.log(35)),
            ("f.lower", [[2e-100, 0], [5e99, np.sqrt(8.75) * 1e100]]),
            ("f.solve [1e-100,2e100]", [0.2e100, 0.2e-100]),
        ],
        atol=0,
    )


def _fixtures():
    rng = np.random.default_rng(10021)
    yield (
        np.array(
            [
                [1, 0],
                [2, 1],
                [3, 1],
                [5, 0],
                [6, 0],
                [4, 1],
                [2, 1],
                [1, 1],
                [3, 1],
                [2, 0],
                [1, 0],
                [3, 0],
            ],
            dtype=float,
        ),
        np.array([1, 2, 2, 3, 4, 5, 5, 6, 8, 9, 10, 12]),
        np.array([1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0]),
    )
    for n, p in [(19, 1), (29, 3)]:
        x = rng.normal(size=(n, p))
        t = rng.permutation(n) if p == 1 else rng.integers(1, 12, n)
        events = rng.binomial(1, 0.65, n)
        events[np.argmin(t)] = 0
        yield x, t, events


def _setup(x, t, e, method):
    return f"""
my rows = {x.tolist()}
my times = {t.tolist()}
my flags = {str(e.astype(bool).tolist()).lower()}
my fit = rows.coxph_ties "{method}" 40 times flags
my tab = fit.table 0.9
my lr = fit.likelihood_ratio
my test = {x[:4].tolist()}
"""


def phreg(suite):
    from statsmodels.duration.hazard_regression import PHReg

    for x, t, e in _fixtures():
        p = x.shape[1]
        for method in ["efron", "breslow"]:
            mod = PHReg(t, x, status=e, ties=method)
            ref = mod.fit(disp=False)
            null_ll = mod.loglike(np.zeros(p))
            statistic = 2 * (ref.llf - null_ll)
            scores = (x - x.mean(axis=0)) @ ref.params
            lo, hi = np.exp(ref.conf_int(alpha=0.1)).T
            weights = x[0] - x[1]
            result = ref.t_test(weights)
            lower, upper = np.exp(result.conf_int(alpha=0.1)[0])
            suite.run(
                ["::methods", "::cox"],
                _setup(x, t, e, method)
                + f"my contrast = fit.hazard_ratio 0.9 {weights.tolist()}\n",
                [
                    ("contrast.hazard_ratio", np.exp(scores[0] - scores[1])),
                    ("contrast.lower", lower),
                    ("contrast.upper", upper),
                    ("contrast.p_value", result.pvalue.item()),
                    ("if fit.converged: 1 else: 0", 1),
                    ("fit.coefficients", ref.params),
                    (f"(rows.coxph_{method} 40 times flags).coefficients", ref.params),
                    ("fit.stderr", ref.bse),
                    ("fit.coefficient_covariance", ref.cov_params()),
                    ("fit.null_loglik", null_ll),
                    ("fit.loglik", ref.llf),
                    ("fit.linear_predictors", scores),
                    ("fit.predict test", scores[:4]),
                    ("predict_log_risk fit test", scores[:4]),
                    ("fit.predict_risk test", np.exp(scores[:4])),
                    ("tab.hazard_ratio", np.exp(ref.params)),
                    ("tab.lower", lo),
                    ("tab.upper", hi),
                    ("tab.p_value", ref.pvalues),
                    ("tab.statistic", ref.tvalues),
                    ("lr.statistic", statistic),
                    ("lr.p_value", stats.chi2.sf(statistic, p)),
                ],
            )


def cox_r(suite):
    def vector(values):
        return f"c({','.join(map(str, values))})"

    for x, t, e in _fixtures():
        n, p = x.shape
        unique = np.unique(t)
        for method in ["efron", "breslow"]:
            script = f"""local({{
                suppressPackageStartupMessages(library(survival))
                d=as.data.frame(matrix({vector(x.ravel())},nrow={n},byrow=TRUE))
                times={vector(t)}
                status={vector(e)}
                m=coxph(Surv(times,status)~.,data=d,ties="{method}",nocenter=NULL,
                        control=coxph.control(eps=1e-12,toler.chol=1e-14,iter.max=40))
                b=basehaz(m,centered=TRUE)
                s=survfit(m,newdata=d[1:2,,drop=FALSE])
                c(coef(m),sqrt(diag(vcov(m))),m$loglik,b$time,b$hazard,s$surv)
            }})"""
            values = suite.r_values([script])
            ts, hazard, s1, s2 = np.asarray(values[2 * p + 2 :]).reshape(4, len(unique))
            suite.run(
                ["::methods", "::cox"],
                _setup(x, t, e, method),
                [
                    ("fit.coefficients", values[:p]),
                    ("fit.stderr", values[p : 2 * p]),
                    ("fit.null_loglik", values[2 * p]),
                    ("fit.loglik", values[2 * p + 1]),
                    ("fit.baseline.times", ts),
                    ("fit.baseline.cumulative_hazard", hazard),
                    ("(cox_baseline fit).survival", np.exp(-hazard)),
                    ("(fit.curve test[0]).survival", s1),
                    ("(cox_curve fit test[1]).survival_values fit.times", s2),
                ],
                rtol=1e-8,
                atol=1e-10,
            )


def cox_lung(suite):
    # Read the fixture directly from the optional R package. No file is
    # copied into the source tree or required by the bundled library.
    script = """local({
        suppressPackageStartupMessages(library(survival))
        d=survival::lung
        m=coxph(Surv(time,status==2)~age+sex,data=d,nocenter=NULL,
                control=coxph.control(eps=1e-12,toler.chol=1e-14))
        s=survfit(m,newdata=d[c(1,8),,drop=FALSE])
        c(nrow(d),d$age,d$sex,d$time,d$status,coef(m),sqrt(diag(vcov(m))),
          m$loglik,summary(s,times=c(0,50,100,200,400,800))$surv)
    })"""
    values = suite.r_values([script])
    n = int(values[0])
    x, z, t, status = np.array(values[1 : 1 + 4 * n]).reshape(4, n)
    b1, b2, se1, se2, ll0, ll, *curves = values[1 + 4 * n :]
    s1, s2 = np.array(curves).reshape(2, -1)
    setup = f"""
my rows = {np.column_stack([x, z]).tolist()}
my times = {t.tolist()}
my flags = {str((status == 2).tolist()).lower()}
my fit = coxph 35 rows times flags
my grid = [0,50,100,200,400,800]
"""
    suite.run(
        ["::cox", "::survival"],
        setup,
        [
            ("if fit.converged: 1 else: 0", 1),
            ("fit.n", n),
            ("fit.observed", np.sum(status == 2)),
            ("fit.coefficients", [b1, b2]),
            ("fit.stderr", [se1, se2]),
            ("fit.null_loglik", ll0),
            ("fit.loglik", ll),
            ("survival_values (fit.curve rows[0]) grid", s1),
            ("survival_values (fit.curve rows[7]) grid", s2),
        ],
        rtol=1e-8,
        atol=1e-10,
    )
