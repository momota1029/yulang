"""Rows, trained pipelines, interval calibration and model inspection."""

import numpy as np


def regression_pipeline(suite):
    from sklearn.linear_model import LinearRegression, Ridge
    from sklearn.metrics import mean_absolute_error
    from sklearn.model_selection import PredefinedSplit, cross_val_predict
    from sklearn.neighbors import KNeighborsRegressor
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import PolynomialFeatures, StandardScaler

    rng = np.random.default_rng(916)
    x = rng.normal(size=(24, 3))
    x[0, 0] = 100
    x[3, 1] = -50
    y = np.sin(x[:, 0]) + x[:, 1] - 0.3 * x[:, 2] + rng.normal(scale=0.3, size=24)
    test = rng.normal(size=(5, 3))
    folds = np.arange(len(x)) % 4
    split = PredefinedSplit(folds)
    setup = f"""
my rows = {x.tolist()}
my y = {y.tolist()}
my test = {test.tolist()}
my ids = {folds.tolist()}
"""
    modules = [
        "::prediction",
        "::metrics",
        "::model",
        "::features",
        "::regularized",
        "::learners",
        "::methods",
    ]
    for trainer, estimator in [
        ("linear_estimator lm", LinearRegression()),
        ("linear_estimator (ridge 3)", Ridge(alpha=3)),
        ("knn_estimator 4", KNeighborsRegressor(n_neighbors=4)),
        ("knn_regressor 4", KNeighborsRegressor(n_neighbors=4)),
        (
            "fit_regressor z_scaler (knn_regressor 4)",
            make_pipeline(StandardScaler(), KNeighborsRegressor(n_neighbors=4)),
        ),
        (
            "fit_regressor z_scaler (linear_estimator (ridge 3))",
            make_pipeline(StandardScaler(), Ridge(alpha=3)),
        ),
        (
            "fit_regressor z_scaler (knn_estimator 4)",
            make_pipeline(StandardScaler(), KNeighborsRegressor(n_neighbors=4)),
        ),
        (
            "fit_regressor (polynomial_map 2) (linear_estimator (ridge 5))",
            make_pipeline(PolynomialFeatures(2, include_bias=False), Ridge(alpha=5)),
        ),
    ]:
        estimator.fit(x, y)
        predict = estimator.predict(test)
        oof = cross_val_predict(estimator, x, y, cv=split)
        scores = [mean_absolute_error(y[te], oof[te]) for _, te in split.split()]
        cases = [
            ("model.predict_one test[0]", predict[0]),
            ("model.predict test", predict),
            ("model.predict_rows test", predict),
            ("rows.cross_fit ids train y", oof),
            ("res.predictions", oof),
            ("res.scores", scores),
            ("res.mean", np.mean(scores)),
            ("res.sd", np.std(scores, ddof=1)),
        ]
        program = (
            setup
            + f"""
my train = {trainer}
my model = train rows y
my res = rows.evaluate_folds ids train mae y
"""
        )
        suite.run(modules, program, cases)


def conformal(suite):
    rng = np.random.default_rng(553)
    for size in [4, 10, 24, 39]:
        x = rng.normal(size=(size, 2))
        fit = 2 * x[:, 0] + 3 * x[:, 1]
        y = fit + rng.normal(size=size)
        test = rng.normal(size=(13, 2))
        pred = 2 * test[:, 0] + 3 * test[:, 1]
        actual = pred + rng.normal(size=len(pred))
        setup = f"""
struct plane {{a:float, b:float}} with:
    impl Predictor:
        pub m.predict_one row = m.a*row[0]+m.b*row[1]
my model = plane {{a:2,b:3}}
my x = {x.tolist()}
my y = {y.tolist()}
my test = {test.tolist()}
my actual = {actual.tolist()}
"""
        cases = [("model.predict_rows x", fit)]
        for j, level in enumerate([0.5, 0.8, size / (size + 1)]):
            k = next(i for i in range(1, size + 1) if i / (size + 1) >= level)
            q = np.partition(np.abs(y - fit), k - 1)[k - 1]
            distance = np.maximum(0, np.abs(actual - pred) - q)
            setup += f"""
my cal{j} = model.split_conformal {level} x y
my bounds{j} = cal{j}.conformal_interval test
my quality{j} = actual.interval_report {level} bounds{j}.lower bounds{j}.upper
"""
            cases += [
                (f"cal{j}.radius", q),
                (f"bounds{j}.lower", pred - q),
                (f"bounds{j}.estimate", pred),
                (f"bounds{j}.upper", pred + q),
                (f"quality{j}.coverage", np.mean(distance == 0)),
                (f"quality{j}.mean_width", 2 * q),
                (f"quality{j}.winkler", 2 * q + 2 / (1 - level) * distance.mean()),
            ]
        suite.run(["::prediction", "::methods"], setup, cases)


def inspection(suite):
    from check_columns import uniform_indices
    from sklearn.inspection import partial_dependence
    from sklearn.linear_model import LinearRegression
    from sklearn.metrics import mean_squared_error
    from sklearn.neighbors import KNeighborsRegressor

    rng = np.random.default_rng(283)
    train = rng.normal(size=(18, 3))
    test = rng.normal(size=(9, 3))

    def target(x):
        return x[:, 0] * x[:, 1] + 2 * x[:, 1] + rng.normal(size=len(x))

    y = target(train)
    actual = target(test)
    for method, estimator in [
        ("linear_estimator lm", LinearRegression()),
        ("knn_estimator 3", KNeighborsRegressor(n_neighbors=3)),
    ]:
        estimator.fit(train, y)
        setup = f"""
my train = {train.tolist()}
my y = {y.tolist()}
my test = {test.tolist()}
my actual = {actual.tolist()}
my model = {method} train y
my importance = model.permutation_importance 174 5 mse test actual
my batch1 = model.permutation_importance 174 2 mse test actual
my batch2 = model.permutation_importance batch1.seed 3 mse test actual
"""
        cases = []
        for j in range(test.shape[1]):
            reference = partial_dependence(
                estimator, test, [j], grid_resolution=5, kind="both", method="brute"
            )
            grid = reference.grid_values[0].tolist()
            cases += [
                (f"model.ice_curves {j} {grid} test", reference.individual[0]),
                (f"model.partial_dependence {j} {grid} test", reference.average[0]),
            ]
        base = mean_squared_error(actual, estimator.predict(test))
        seed = 174
        scores = []
        for _ in range(5):
            seed, indices = uniform_indices(seed, len(test), len(test), False)
            changes = []
            for j in range(test.shape[1]):
                permuted = test.copy()
                permuted[:, j] = test[indices, j]
                changes.append(mean_squared_error(actual, estimator.predict(permuted)) - base)
            scores.append(changes)
        values = np.array(scores).T
        cases += [
            ("importance.baseline", base),
            ("importance.importances", values),
            ("importance.mean", values.mean(axis=1)),
            ("importance.sd", values.std(axis=1)),
            ("importance.seed", seed),
            ("batch1.importances", values[:, :2]),
            ("batch2.importances", values[:, 2:]),
            ("batch2.seed", seed),
            ("test", test),
        ]
        suite.run(["::prediction", "::metrics", "::model", "::methods"], setup, cases)
