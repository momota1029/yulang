"""Baseline and ordered response models. Use nonconsecutive, unsorted category IDs."""

import numpy as np
from scipy import optimize, special, stats

LEVELS = np.array([20, -7, 310, 0])
X = np.array([[-2, 0], [-1, 1], [0, 0], [1, 1], [2, 0], [0, 1], [2, 1], [-2, 1]], dtype=float)
COUNTS = np.array(
    [
        [6, 4, 2, 1],
        [4, 5, 3, 1],
        [3, 3, 4, 2],
        [3, 2, 4, 4],
        [1, 1, 3, 6],
        [1, 3, 4, 3],
        [1, 1, 2, 4],
        [3, 3, 1, 1],
    ]
)
METHODS = {
    "multinomial": ("grouped_multinomial", "multinomial_logit"),
    "logit": ("grouped_ordinal_logit", "ordinal_logit"),
    "probit": ("grouped_ordinal_probit", "ordinal_probit"),
}


def expanded(counts=COUNTS):
    i, j = np.nonzero(counts)
    return np.repeat(X[i], counts[i, j], axis=0), np.repeat(j, counts[i, j])


def setup(name, k=4, individual=False):
    a, b = METHODS[name]
    counts = COUNTS[:, :k]
    levels = LEVELS[:k]
    program = f"""
my levels = {levels.tolist()}
my x = {X.tolist()}
my counts = {counts.tolist()}
my m = x.{a} 150 levels counts
"""
    if individual:
        x, y = expanded(counts)
        program += f"""
my rows = {x.tolist()}
my labels = {levels[y].tolist()}
my fit = rows.{b} 150 levels labels
"""
    return program


def probabilities(name, k, b, x):
    if name == "multinomial":
        features = np.column_stack([np.ones(len(x)), x])
        logits = features @ b.reshape(k - 1, -1).T
        return special.softmax(np.column_stack([np.zeros(len(x)), logits]), axis=1)
    eta = x @ b[:2]
    cdf = stats.logistic.cdf if name == "logit" else special.ndtr
    cumulative = cdf(b[None, 2:] - eta[:, None])
    return np.diff(cumulative, axis=1, prepend=0.0, append=1.0)


def reference(name, k):
    counts = COUNTS[:, :k]

    def likelihood(b):
        p = probabilities(name, k, b, X)
        if (p <= 0).any():
            return 1e8
        return -np.sum(counts * np.log(p))

    # Numerical differentiation on the original coefficient and threshold scales.
    initial = (
        np.zeros(3 * (k - 1)) if name == "multinomial" else np.r_[0, 0, np.linspace(-1, 1, k - 1)]
    )
    result = optimize.minimize(likelihood, initial, method="BFGS", jac="3-point", tol=1e-8)
    assert np.linalg.norm(result.jac) < 1e-5, result
    b = result.x
    h = 2.0e-4
    eye = np.eye(len(b)) * h

    def mixed(u, v):
        return (
            likelihood(b + u + v)
            + likelihood(b - u - v)
            - likelihood(b - u + v)
            - likelihood(b + u - v)
        ) / (4 * h**2)

    information = np.array([[mixed(u, v) for v in eye] for u in eye])
    return b, np.linalg.inv(information), -result.fun


def categorical_models(suite):
    # For a saturated single row the fitted frequencies are empirical.
    # Add the counts in integers so the last probability is still positive.
    counts = np.array([4683929878908585, 4323269375832405, 1])
    n = int(counts.sum())
    for line in [counts, counts[::-1]]:
        probs = line / n
        for call, law in [
            ("grouped_ordinal_logit", stats.logistic),
            ("grouped_ordinal_probit", stats.norm),
        ]:
            suite.run(
                ["::categorical"],
                f"my m = {call} 60 [1,2,3] [[]] [{line.tolist()}]",
                [
                    ("m.coefficients", [law.ppf(probs[0]), law.isf(probs[-1])]),
                    ("m.fitted[0]", probs),
                ],
                atol=0,
                rtol=1e-11,
            )

    for k in (2, 4):
        for name in METHODS:
            b, cov, ll = reference(name, k)
            p = probabilities(name, k, b, X)
            pred = np.argmax(p, axis=1)
            ids = LEVELS[:k]
            counts = COUNTS[:, :k]
            n = counts.sum()
            hit = np.sum(counts[np.arange(len(pred)), pred]) / n

            def avg(rows, name=name, k=k, b=b):
                return probabilities(name, k, b, rows).mean(axis=0)

            h = 1e-5
            derivatives = [(avg(X + u) - avg(X - u)) / (2 * h) for u in np.eye(X.shape[1]) * h]
            before, after = X.copy(), X.copy()
            before[:, 1] = 0
            after[:, 1] = 1
            suite.run(
                ["::methods"],
                setup(name, k, True),
                [
                    ("if m.converged and fit.converged: 1 else: 0", 1),
                    ("m.n", n),
                    ("m.category_ids", ids),
                    ("m.coefficients", b),
                    ("m.estimates.stderr", np.sqrt(np.diag(cov))),
                    ("m.vcov", cov),
                    ("m.log_likelihood", ll),
                    ("m.aic", 2 * len(b) - 2 * ll),
                    ("m.bic", np.log(n) * len(b) - 2 * ll),
                    ("m.predict x", ids[pred]),
                    ("m.predict_category x[0]", ids[pred[0]]),
                    ("m.fitted", p),
                    ("m.predict_proba x", p),
                    ("m.predict_log_proba x", np.log(p)),
                    ("m.marginal_effects x", np.array(derivatives).T),
                    ("m.change 1 0 1 x", avg(after) - avg(before)),
                    ("m.score rows labels", hit),
                    ("m.loss rows labels", -ll / n),
                    ("fit.coefficients", b),
                    ("fit.vcov", cov),
                    ("fit.predict_proba x", p),
                    ("fit.log_likelihood", ll),
                    (
                        "labels.confusion_counts levels (fit.predict rows)",
                        counts.T @ np.eye(k)[pred],
                    ),
                ],
                rtol=2e-6,
                atol=4e-7,
            )
    suite.run(
        ["::methods"],
        setup("probit")
        + """
my tail = m.predict_log_proba [[-200,1],[200,0]]
""",
        [("if tail[0][3] < -750.0 and tail[1][0] < -750.0: 1 else: 0", 1)],
    )


def statsmodels_categories(suite):
    from statsmodels.discrete.discrete_model import MNLogit
    from statsmodels.miscmodels.ordinal_model import OrderedModel

    x, y = expanded()
    a = np.column_stack([np.ones(len(x)), x])
    result = MNLogit(y, a).fit(disp=False)
    suite.run(
        ["::methods"],
        setup("multinomial", individual=True),
        [
            ("m.coefficients", result.params.T.ravel()),
            ("m.vcov", result.cov_params()),
            ("m.log_likelihood", result.llf),
            ("m.marginal_effects rows", result.get_margeff().margeff.T),
            ("m.predict_proba rows", result.predict(a)),
        ],
        atol=3e-7,
    )
    for name in ["logit", "probit"]:
        model = OrderedModel(y, x, distr=name)
        result = model.fit(method="bfgs", gtol=1e-9, disp=False)
        cuts = model.transform_threshold_params(result.params)[1:-1]
        transform = np.eye(len(result.params))
        transform[2:, 2:] = np.tril(np.ones((3, 3))) * np.r_[1.0, np.diff(cuts)]
        suite.run(
            ["::methods"],
            setup(name),
            [
                ("m.coefficients", np.r_[result.params[:2], cuts]),
                ("m.vcov", transform @ result.cov_params() @ transform.T),
                ("m.log_likelihood", result.llf),
                ("m.fitted", model.predict(result.params, exog=X)),
            ],
            atol=1e-5,
            rtol=1e-5,
        )


def sklearn_categories(suite):
    from sklearn.linear_model import LogisticRegression

    x, y = expanded()
    ref = LogisticRegression(tol=1e-10, max_iter=500)
    if "alpha" in ref.get_params():
        ref.set_params(alpha=0.0)
    else:
        ref.set_params(C=np.inf)
    ref.fit(x, y)
    beta = np.column_stack([ref.intercept_, ref.coef_])
    suite.run(
        ["::methods"],
        setup("multinomial"),
        [
            ("m.coefficients", (beta[1:] - beta[0]).ravel()),
            ("m.predict_proba x", ref.predict_proba(X)),
            ("m.predict x", LEVELS[ref.predict(X)]),
        ],
        atol=2e-7,
    )


def r_categories(suite):
    x, y = expanded()

    def vec(v):
        return "c(" + ",".join(map(str, v)) + ")"

    for name in METHODS:
        if name == "multinomial":
            fit = "nnet::multinom(y~a+b,d,trace=FALSE,Hess=TRUE,maxit=500,reltol=1e-13)"
            coef = "t(coef(m))"
        else:
            link = "logistic" if name == "logit" else "probit"
            fit = f'MASS::polr(y~a+b,d,method="{link}",Hess=TRUE,control=list(reltol=1e-13))'
            coef = "coef(m),m$zeta"
        ref = np.array(
            suite.r_values(
                [
                    f"""local({{
            d=data.frame(y=ordered({vec(y)}),a={vec(x[:, 0])},b={vec(x[:, 1])})
            m={fit}
            c(logLik(m),AIC(m),{coef},sqrt(diag(vcov(m))),t(predict(m,d,type="probs")))
        }})"""
                ]
            )
        )
        size = 9 if name == "multinomial" else 5
        suite.run(
            ["::methods"],
            setup(name, individual=True),
            [
                ("m.log_likelihood", ref[0]),
                ("m.aic", ref[1]),
                ("m.coefficients", ref[2 : 2 + size]),
                ("m.stderr", ref[2 + size : 2 + 2 * size]),
                ("m.predict_proba rows", ref[2 + 2 * size :].reshape(-1, 4)),
            ],
            atol=2e-5,
            rtol=1e-5,
        )
