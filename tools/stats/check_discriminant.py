"""Shared and class-specific Gaussian likelihoods under three prior choices."""

import json

import numpy as np
from scipy import special, stats


def discriminants(suite):
    from sklearn import __version__
    from sklearn.discriminant_analysis import (
        LinearDiscriminantAnalysis,
        QuadraticDiscriminantAnalysis,
    )

    # Since 1.9 the default SVD solver uses ML covariance divisors.
    suffix = "_mle" if tuple(map(int, __version__.split(".")[:2])) >= (1, 9) else ""
    rng = np.random.default_rng(931)
    for p in [1, 3, 5]:
        class_ids = np.repeat([0, 1, 2], [13, 18, 12])
        classes = np.array(["c", "a", "b"])
        labels = classes[class_ids]
        x = rng.normal(size=(len(labels), p))
        x[:, 0] += class_ids * 0.7
        x *= 1 + 0.1 * class_ids[:, None]
        test = rng.normal(size=(8, p))
        setup = f"""
my rows = {x.tolist()}
my labels = {json.dumps(labels.tolist())}
my test = {test.tolist()}
"""
        for name, cls in (
            ("lda", LinearDiscriminantAnalysis),
            ("qda", QuadraticDiscriminantAnalysis),
        ):
            for weights in (None, [1, 2, 7]):
                priors = None if weights is None else np.array(weights) / sum(weights)
                model = cls(priors=priors).fit(x, class_ids)
                expected = model.predict_proba(test)
                predicted = classes[model.predict(test)]
                adjust = "" if weights is None else f".with_priors {weights}"
                program = (
                    setup
                    + f"""
my model = (rows.{name}{suffix} labels){adjust}
my expected = {json.dumps(predicted.tolist())}
"""
                )
                cases = [
                    ("model.priors", model.priors_),
                    ("model.means", model.means_),
                    ("model.predict_proba test", expected),
                    ("model.predict_log_proba test", np.log(expected)),
                    ("model.score test expected", 1),
                    ("model.summary.features", p),
                ]
                suite.run(["::methods"], program, cases)


def regularized_discriminants(suite):
    rng = np.random.default_rng(23)
    for p in [2, 10]:
        groups = [
            rng.normal(loc=idx, scale=idx + 1, size=(n, p)) for idx, n in enumerate([3, 4, 5])
        ]
        x = np.vstack(groups)
        y = [label for label, group in zip("abc", groups, strict=True) for _ in group]
        test = rng.normal(size=(9, p))
        priors = np.array([len(g) / len(x) for g in groups])
        covs = [np.cov(g, rowvar=False) for g in groups]
        pooled = sum((len(g) - 1) * s for g, s in zip(groups, covs, strict=True)) / (
            len(x) - len(groups)
        )
        setup = f"""
my x = {x.tolist()}
my labels = {json.dumps(y)}
my test = {test.tolist()}
"""
        for family in ("lda", "qda"):
            for w in (0.25, 1.0):
                logp = []
                for group, s, pi in zip(groups, covs, priors, strict=True):
                    target = pooled if family == "lda" else s
                    scale = (1 - w) * target + w * target.trace() / p * np.eye(p)
                    logp.append(
                        stats.multivariate_normal(group.mean(axis=0), scale).logpdf(test)
                        + np.log(pi)
                    )
                values = np.array(logp).T
                program = setup + f"my m = x.shrinkage_{family} {w} labels\n"
                suite.run(
                    ["::methods"],
                    program,
                    [
                        ("m.predict_log_proba test", special.log_softmax(values, axis=1)),
                        ("m.predict_proba test", special.softmax(values, axis=1)),
                    ],
                )


def mass_iris(suite):
    # Import the data and predictions separately from R. Leave every
    # fifth row out of both training and estimation of the prior.
    x = np.array(suite.r_values(["as.vector(t(as.matrix(iris[,1:4])))"])).reshape(-1, 4)
    y = np.array(suite.r_values(["as.integer(iris$Species)"]), dtype=int)
    mask = np.arange(len(x)) % 5 == 0
    setup = f"""
my x = {x[~mask].tolist()}
my labels = {json.dumps(y[~mask].astype(str).tolist())}
my test = {x[mask].tolist()}
my actual = {json.dumps(y[mask].astype(str).tolist())}
"""
    for method in ("moment", "mle"):
        suffix = "" if method == "moment" else "_mle"
        for name in ("lda", "qda"):
            for prior in ("NULL", "c(0.15,0.35,0.5)"):
                reference = (
                    """local({
                    held = seq_len(nrow(iris)) %% 5 == 1
                    x = as.matrix(iris[,1:4])
                    y = iris$Species
                    fit = MASS::NAME(x[!held,],y[!held],method="METHOD")
                    p = predict(fit,x[held,]PRIOR)
                    c(sum(p$class == y[held]),as.vector(t(p$posterior)))
                })""".replace("NAME", name)
                    .replace("METHOD", method)
                    .replace("PRIOR", "" if prior == "NULL" else ",prior=" + prior)
                )
                actual = suite.r_values([reference])
                weights = "" if prior == "NULL" else ".with_priors [15,35,50]"
                suite.run(
                    ["::methods"],
                    setup + f"my m = (x.{name}{suffix} labels){weights}\n",
                    [
                        ("m.score test actual", actual[0] / mask.sum()),
                        ("m.predict_proba test", np.array(actual[1:]).reshape(-1, 3)),
                    ],
                    atol=1e-14,
                    rtol=1e-9,
                )
