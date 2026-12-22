"""Training-only estimators, aligned groups, and held-out reconstruction."""

import json

import numpy as np


def grouped(suite):
    import pandas as pd

    rng = np.random.default_rng(2019)
    x = rng.integers(-3, 8, size=85)
    labels = rng.choice(["a", "あ", "bc", "", "a:b"], size=len(x))
    labels[1] = "z"
    frame = pd.Series(x.astype(float))
    groups = frame.groupby(labels, sort=False)
    setup = f"""
my keys = {json.dumps(labels.tolist(), ensure_ascii=False)}
my x = {x.tolist()}
my g = x.group_by keys
my d = g.summary
"""
    suite.run(
        ["", "::methods", "::series"],
        setup,
        [
            ("d.n", groups.size()),
            ("d.mean", groups.mean()),
            ("d.psd", groups.std(ddof=0)),
            ("d.min", groups.min()),
            ("d.max", groups.max()),
            ("d.median", groups.median()),
            ("d.q1", groups.quantile(0.25)),
            ("d.q3", groups.quantile(0.75)),
            ("g.rank", groups.rank()),
            ("g.center", frame - groups.transform("mean")),
            ("g.broadcast median", groups.transform("median")),
            ("g.transform cumsum", groups.cumsum()),
            ("(g.summarize sum).values", groups.sum()),
            ("(keys.group_indices).indices[0]", groups.indices[labels[0]]),
        ],
    )


def features(suite):
    from sklearn.decomposition import PCA
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import (
        MinMaxScaler,
        PolynomialFeatures,
        RobustScaler,
        StandardScaler,
        normalize,
    )

    rng = np.random.default_rng(812)
    train = rng.normal(size=(37, 4)) * [2, 1, 5, 1] + [3, 4, 1, -4]
    test = rng.normal(size=(7, 4)) + [5, -1, 1, -2]
    setup = f"""
my train = {train.tolist()}
my test = {test.tolist()}
my full = train.pca
my fit = full.truncate_pca 2
my scores = fit.transform test
my step = train.fit_pipeline z_scaler (pca_transform 2)
my scaled = train.standardizer
"""
    pca = PCA(svd_solver="full").fit(train)
    reduced = PCA(n_components=2, svd_solver="full").fit(train)
    pipeline = make_pipeline(StandardScaler(), PCA(n_components=2, svd_solver="full")).fit(train)
    cases = [
        ("train.normalize_rows", normalize(train)),
        ("scaled.inverse_standardize (scaled.standardize test)", test),
        ("fit.explained_ratio", reduced.explained_variance_ratio_),
        ("fit.variance", reduced.explained_variance_),
        (
            "full.retained_components 0.9",
            np.searchsorted(np.cumsum(pca.explained_variance_ratio_), 0.9) + 1,
        ),
        ("full.inverse_pca (full.project_pca test)", test),
        ("fit.inverse_transform scores", reduced.inverse_transform(reduced.transform(test))),
        ("step.reconstruct test", pipeline.inverse_transform(pipeline.transform(test))),
    ]
    for name, model in [
        ("z_scaler", StandardScaler()),
        ("minmax_scaler", MinMaxScaler()),
        ("robust_scaler", RobustScaler()),
    ]:
        fit = model.fit(train)
        cases.append((f"train.{name}.transform test", fit.transform(test)))
        cases.append((f"train.{name}.inverse_transform test", fit.inverse_transform(test)))
    suite.run(["::methods", "::features"], setup, cases)
    cases = []
    for degree in (1, 2, 3, 4):
        for interactions in (True, False):
            model = PolynomialFeatures(
                degree=degree, interaction_only=interactions, include_bias=False
            )
            name = "interaction_features" if interactions else "polynomial_features"
            cases.append((f"{name} {degree} test", model.fit(train).transform(test)))
    suite.run(["::features"], f"my test = {test.tolist()}", cases)
    constant = train.copy()
    constant[:, 1] = 3
    x = rng.integers(-3, 5, size=127)
    b = np.quantile(x, np.arange(1, 12) / 12)
    setup = f"""
my train = {constant.tolist()}
my test = {test.tolist()}
my x = {x.tolist()}
my bounds = quantile_breaks 12 x
"""
    suite.run(
        ["::features", "::methods"],
        setup,
        [
            ("bounds", b),
            ("bucketize bounds x", np.digitize(x, b)),
            ("bucketize_right bounds x", np.digitize(x, b, right=True)),
            ("train.z_scaler.transform test", StandardScaler().fit(constant).transform(test)),
            ("train.robust_scaler.transform test", RobustScaler().fit(constant).transform(test)),
            ("train.minmax_scaler.transform test", MinMaxScaler().fit(constant).transform(test)),
        ],
    )
