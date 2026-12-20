"""Enclose the exact-data reference for the ordinary two-file --report fit.

Use python-flint 0.9.0. This is an independent check for moderate full-rank
tables. No binary64 conversion
is used when reading either decimal input or printed results.
"""
import argparse
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

from flint import arb, arb_mat, ctx


HERE = Path(__file__).resolve().parent
EXAMPLES = HERE.parents[1] / "examples"
FIELDS = ("estimate", "se", "lower", "upper", "statistic", "p")
LINE = re.compile(r"(linear|logistic)\[(\d+)\] SE (\S+) CI95 \((\S+), (\S+)\) statistic (\S+) p (\S+)")


def table(path):
    rows = [[arb(s.strip()) for s in line.split(",")]
            for line in path.read_text().splitlines() if line]
    x = arb_mat([[1, *row[:-2]] for row in rows])
    return x, arb_mat([[r[-2]] for r in rows]), arb_mat([[r[-1]] for r in rows])


def student(df, t):
    if abs(t) < arb("1e-20"):
        # The maximum t density is below 1/2, including at df=1.
        return arb(1, abs(t).abs_upper())
    z = df / (df + t*t)
    return z.beta_lower(arb(df)/2, arb(1)/2, regularized=True)


def critical(df):
    lo, hi = arb(0), arb(16)
    target = arb("0.05")
    if not student(df, lo) > target or not student(df, hi) < target:
        raise ArithmeticError("cannot bracket the t quantile")
    for _ in range(96):
        mid = (lo + hi)/2
        prob = student(df, mid)
        if prob > target:
            lo = mid
        elif prob < target:
            hi = mid
        else:
            raise ArithmeticError("inconclusive t comparison")
    return lo.union(hi)


def linear(x, y):
    df = x.nrows() - x.ncols()
    if df <= 0:
        raise ValueError("positive residual degrees of freedom required")
    xt = x.transpose()
    covariance = (xt*x).inv()
    beta = covariance*(xt*y)
    residual = y - x*beta
    scale = (residual.transpose()*residual)[0, 0]/df
    return beta, covariance*scale, critical(df), lambda t: student(df, t)


def logistic(x, labels, initial):
    # Positive definite for full column rank and finite coefficients.
    def system(b):
        logits = x*b
        prob = [1/(1+(-logits[i, 0]).exp()) for i in range(x.nrows())]
        gradient = xt*(arb_mat([[v] for v in prob]) - labels)
        weighted = arb_mat([[v*(1-v)*x[i, j] for j in range(p)] for i, v in enumerate(prob)])
        return gradient, xt*weighted

    p = x.ncols()
    xt = x.transpose()
    center = arb_mat([[arb(s)] for s in initial]).mid()
    # These point updates choose a candidate only. The inclusion below
    # must succeed independently of their accuracy.
    for _ in range(2):
        gradient, info = system(center)
        center = (center - info.inv()*gradient).mid()

    gradient, info = system(center)
    preconditioner = info.inv()
    radius = arb("1e-28")
    offsets = arb_mat([[arb(0, radius)] for _ in range(p)])
    box = center + offsets
    _, enclosure = system(box)
    identity = arb_mat([[int(i == j) for j in range(p)] for i in range(p)])
    image = (identity - preconditioner*enclosure)*offsets - preconditioner*gradient
    if not all(abs(image[i, 0]) < radius for i in range(p)):
        raise ArithmeticError("logistic root not certified by interval inclusion")
    z = arb(2).sqrt()*arb("0.95").erfinv()
    return box, enclosure.inv(), z, lambda t: (abs(t)/arb(2).sqrt()).erfc()


def compare(name, fields, expected, details, keys=FIELDS):
    # Bound each absolute discrepancy, including the radius of the
    # reference and the conversion of the printed decimal. Compare the
    # bounds as balls, so indeterminate comparisons cannot pass.
    worst = arb(0)
    for key, shown, reference in zip(keys, fields, expected, strict=True):
        if key == "p" and shown == "<1e-280":
            if not reference < arb("1e-280"):
                raise ArithmeticError(f"{name} tail not certified")
            if details:
                print(f"{name}.{key} reference {reference.str(12)} verified <1e-280")
            continue
        error = (arb(shown) - reference).abs_upper()
        scaled = error/(1+abs(reference))
        if not scaled < arb("1e-9"):
            raise ArithmeticError(f"{name}.{key}: {shown} vs {reference}")
        if key == "p" and not error < arb("1e-7")*reference:
            raise ArithmeticError(f"{name}: excessive relative p-value error")
        worst = worst.max(scaled)
        if details:
            print(f"{name}.{key} reference {reference.str(24)} abs_error <= {error.str(6)}")
    return worst


def check(binary, name, train, test, details=False):
    cmd = [binary, "run", EXAMPLES / "22_variable_fit.yu", "--", train, test, "--report"]
    report = subprocess.check_output(cmd, text=True, timeout=180)
    lines = report.splitlines()
    x, y, labels = table(train)
    worst = arb(0)
    for model in ("linear", "logistic"):
        row = next(line for line in lines if line.startswith(model + " ["))
        values = row.split("[", 1)[1].removesuffix("]").split(", ")
        tests = [m for line in lines if (m := LINE.fullmatch(line)) and m[1] == model]
        if len(values) != x.ncols() or [int(m[2]) for m in tests] != list(range(x.ncols())):
            raise ValueError(f"missing or reordered {model} estimates")
        result = linear(x, y) if model == "linear" else logistic(x, labels, values)
        b, cov, critical_value, tail = result
        for j, m in enumerate(tests):
            estimate = b[j, 0]
            se = cov[j, j].sqrt()
            if not se > 0:
                raise ArithmeticError("standard error not separated from zero")
            width = critical_value*se
            statistic = estimate/se
            ref = (estimate, se, estimate-width, estimate+width, statistic, tail(statistic))
            shown = (values[j], *m.groups()[2:])
            err = compare(f"{model}[{j}]", shown, ref, details)
            worst = worst.max(err)
    print(f"{name}: {2*x.ncols()} coefficients, maximum scaled error bound {worst.str(5)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--files", nargs=2, type=Path, metavar=("TRAIN", "TEST"))
    parser.add_argument("--synthetic", action="store_true", help="also needs NumPy")
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve()
    ctx.prec = 256
    train, test = args.files or [EXAMPLES / f"fit-{part}.csv" for part in ("train", "test")]
    check(binary, train.name, train, test, args.details)
    if args.synthetic:
        generate = runpy.run_path(str(HERE / "2026-12-20-fit-stability.py"))["generate"]
        with tempfile.TemporaryDirectory() as directory:
            for name, paths in generate(Path(directory)).items():
                if name != "rare":  # No finite ordinary logistic fit on this table.
                    check(binary, name, *paths, args.details)


if __name__ == "__main__":
    main()
