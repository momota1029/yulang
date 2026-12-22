"""Check ties, class order and held-out probability estimates."""

import ast
import csv
import json
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from scipy.special import log_softmax, softmax


def curves(suite):
    from sklearn import metrics
    from sklearn.calibration import calibration_curve

    rng = np.random.default_rng(991)
    y = rng.integers(0, 2, size=97)
    ps = rng.integers(0, 17, size=len(y)) / 16
    fpr, tpr, thresholds = metrics.roc_curve(y, ps, drop_intermediate=False)
    precision, recall, cut = metrics.precision_recall_curve(y, ps)
    actual, predicted = calibration_curve(y, ps, n_bins=8, strategy="uniform")
    sizes = np.bincount(np.searchsorted(np.arange(1, 8) / 8, ps), minlength=8)
    f = [metrics.fbeta_score(y, ps >= t, beta=2) for t in thresholds[1:]]
    j = tpr[1:] - fpr[1:]
    setup = f"""
my y = {y.tolist()}
my ps = {ps.tolist()}
my roc = roc_curve y ps
my pr = precision_recall_curve y ps
my c = threshold_counts y ps
my bins = calibration_curve 8 y ps
my f = fbeta_threshold 2 y ps
my j = youden_threshold y ps
"""
    suite.run(
        ["::metrics"],
        setup,
        [
            ("roc.tpr", tpr),
            ("roc.fpr", fpr),
            ("c.thresholds", thresholds[1:]),
            ("c.tp", np.rint(tpr[1:] * y.sum())),
            ("c.fp", np.rint(fpr[1:] * (len(y) - y.sum()))),
            ("pr.thresholds", cut),
            ("pr.precision", precision),
            ("pr.recall", recall),
            ("auc roc.fpr roc.tpr", metrics.roc_auc_score(y, ps)),
            ("auc pr.recall pr.precision", metrics.auc(recall, precision)),
            ("average_precision y ps", metrics.average_precision_score(y, ps)),
            ("bins.observed", actual),
            ("bins.predicted", predicted),
            ("bins.counts", sizes[sizes > 0]),
            ("bins.ece", np.average(abs(actual - predicted), weights=sizes[sizes > 0])),
            ("f.threshold", thresholds[1:][np.argmax(f)]),
            ("f.value", max(f)),
            ("j.threshold", thresholds[1:][j.argmax()]),
            ("j.value", j.max()),
        ],
    )


def classifiers(suite):
    from sklearn import metrics
    from sklearn.naive_bayes import GaussianNB
    from sklearn.neighbors import (
        KNeighborsClassifier,
        KNeighborsRegressor,
        NearestCentroid,
    )

    rng = np.random.default_rng(6332)
    levels = np.array(["z", "a", "m"])
    labels = levels[np.arange(54) % 3]
    x = rng.normal(size=(len(labels), 5)) + 0.7 * (labels == "z")[:, None]
    y = rng.normal(size=len(x))
    test = rng.normal(size=(18, 5))
    true = levels[np.arange(len(test)) % 3]
    xtext = json.dumps(labels.tolist())
    setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my labels = {xtext}
my test = {test.tolist()}
my actual = {json.dumps(true.tolist())}
my a = knn_classifier 5 x labels
my b = gaussian_nb x labels
my c = nearest_centroid x labels
my d = knn_regressor 4 x y
my levels = class_levels b
my ps = b.predict_proba test
my pred = b.predict test
my report = classification_report actual pred
my areas = multiclass_roc_auc levels actual ps
my kappa = case report.kappa:
    just value -> value
    nil -> builtin::abort "missing kappa"
my mcc = case report.matthews:
    just value -> value
    nil -> builtin::abort "missing MCC"
"""
    nb = GaussianNB().fit(x, labels)
    near = KNeighborsClassifier(n_neighbors=5).fit(x, labels)
    reg = KNeighborsRegressor(n_neighbors=4).fit(x, y)
    centroid = NearestCentroid().fit(x, labels)
    order = np.searchsorted(nb.classes_, levels)
    ps = nb.predict_proba(test)
    pred = nb.predict(test)
    precision, recall, f1, count = metrics.precision_recall_fscore_support(
        true, pred, labels=levels, zero_division=0, average=None
    )
    areas = [metrics.roc_auc_score(true == c, ps[:, i]) for i, c in zip(order, levels, strict=True)]
    loc = {name: i for i, name in enumerate(levels)}
    scores = [1000.0, 999.1, -500.0]
    suite.run(
        ["::group", "::classification", "::learners"],
        setup,
        [
            ("a.neighbors test", near.kneighbors(test, return_distance=False)),
            ("a.predict_proba test", near.predict_proba(test)[:, order]),
            ("a.summary.n", len(x)),
            ("d.predict test", reg.predict(test)),
            ("label_codes levels (c.predict test)", [loc[name] for name in centroid.predict(test)]),
            ("ps", ps[:, order]),
            ("b.predict_log_proba test", nb.predict_log_proba(test)[:, order]),
            ("b.score test actual", nb.score(test, true)),
            ("label_codes levels pred", [loc[name] for name in pred]),
            ("report.cells", metrics.confusion_matrix(true, pred, labels=levels)),
            ("report.precision", precision),
            ("report.recall", recall),
            ("report.f1", f1),
            ("report.support", count),
            ("report.macro.f1", f1.mean()),
            ("report.weighted.f1", np.average(f1, weights=count)),
            ("report.balanced_accuracy", metrics.balanced_accuracy_score(true, pred)),
            ("kappa", metrics.cohen_kappa_score(true, pred)),
            ("mcc", metrics.matthews_corrcoef(true, pred)),
            ("multiclass_log_loss levels actual ps", metrics.log_loss(true, ps)),
            (
                "cross_entropy_logits levels actual ps",
                -log_softmax(ps[:, order], axis=1)[
                    np.arange(len(test)), np.arange(len(test)) % 3
                ].mean(),
            ),
            (
                "multiclass_brier levels actual ps",
                np.mean(np.sum((ps - (true[:, None] == nb.classes_)) ** 2, axis=1)),
            ),
            ("areas.auc", areas),
            ("areas.macro", metrics.roc_auc_score(true, ps, multi_class="ovr")),
            ("top_k_accuracy 2 levels actual ps", metrics.top_k_accuracy_score(true, ps, k=2)),
            (f"log_softmax {scores}", log_softmax(scores)),
            (f"softmax {scores}", softmax(scores)),
        ],
    )


def iris(suite):
    from sklearn.metrics import confusion_matrix, log_loss
    from sklearn.naive_bayes import GaussianNB
    from sklearn.neighbors import NearestCentroid
    from sklearn.preprocessing import StandardScaler

    with tempfile.TemporaryDirectory() as tmp:
        table = Path(tmp, "iris.csv")
        subprocess.run(
            ["Rscript", "--vanilla", "-e", "write.csv(datasets::iris,'iris.csv',row.names=FALSE)"],
            cwd=tmp,
            check=True,
            timeout=30,
        )
        with table.open(newline="") as file:
            data = list(csv.reader(file))[1:]
        x = np.array([row[:4] for row in data], dtype=float)
        labels, y = np.unique([row[4] for row in data], return_inverse=True)
        test = np.arange(len(x)) % 5 == 0
        scale = StandardScaler().fit(x[~test])
        train, held = scale.transform(x[~test]), scale.transform(x[test])
        fit, actual = y[~test], y[test]
        nb = GaussianNB().fit(train, fit)
        centroid = NearestCentroid().fit(train, fit)
        # The library breaks ties in favor of the earlier training row.
        d2 = ((held[:, None, :] - train) ** 2).sum(axis=2)
        ids = np.argsort(d2, kind="stable")[:, :5]
        nearest = np.eye(len(labels))[fit[ids]].sum(axis=1).argmax(axis=1)
        expected = [
            (len(train), len(held)),
            nb.score(held, actual),
            log_loss(actual, nb.predict_proba(held)),
            confusion_matrix(actual, nb.predict(held)),
            np.mean(nearest == actual),
            centroid.score(held, actual),
        ]
        output = subprocess.check_output(
            [suite.binary, "run", "examples/stats/iris.yu", "--", table],
            text=True,
            timeout=90,
        )
        for line, want in zip(output.splitlines(), expected, strict=True):
            np.testing.assert_allclose(ast.literal_eval(line), want, rtol=2e-10, atol=2e-12)
            suite.count += 1
