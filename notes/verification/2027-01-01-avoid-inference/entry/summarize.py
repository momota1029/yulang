"""Check coverage and compare entry and total counts for every stage."""
import csv
from pathlib import Path
import sys

src, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
columns = ("entry", "total", "entry_units", "total_units")
sides = ("control", "final")
metrics = ("ports", "solves", "solve_ports", "checks", "snapshots", "expanded")


def read(path, size):
    data, target = {}, {}
    with path.open(newline="") as f:
        for row in csv.DictReader(f):
            case, stage = row["case"], row["stage"]
            assert row["target"] == target.setdefault(case, row["target"])
            counts = tuple(int(row[c]) for c in columns)
            assert 0 <= counts[0] <= counts[1] and 0 <= counts[2] <= counts[3]
            assert stage not in data.setdefault(case, {})
            data[case][stage] = counts
    assert len(data) == size
    stages = tuple(next(iter(data.values())))
    assert all(tuple(x) == stages for x in data.values())
    return target, data


def summary(data, stage, cut):
    if stage == "solve_ports":
        stage, cut = "solves", cut + 2
    return sum(row[stage][cut] for row in data)


with (out / "summary.csv").open("w", newline="") as short, \
     (out / "counts.csv").open("w", newline="") as full:
    small = csv.writer(short, lineterminator="\n")
    large = csv.writer(full, lineterminator="\n")
    small.writerow(["suite", "case", "boundary"] + [
        f"{metric}_{side}" for metric in metrics for side in sides])
    large.writerow(["suite", "case", "target_control", "target_final", "stage"] + [
        f"{col}_{side}" for col in columns for side in sides])
    for suite, size in (("fixed", 43), ("generated", 39)):
        (ta, a), (tb, b) = [read(src / f"{suite}-{side}.csv", size) for side in sides]
        assert tuple(a) == tuple(b)
        for case in a:
            assert tuple(a[case]) == tuple(b[case])
            for stage, values in a[case].items():
                large.writerow([suite, case, ta[case], tb[case], stage] + [
                    n for both in zip(values, b[case][stage]) for n in both])
        for case in ["ALL", *a]:
            pair = [d.values() if case == "ALL" else (d[case],) for d in (a, b)]
            for cut, boundary in enumerate(columns[:2]):
                small.writerow([suite, case, boundary] + [
                    summary(d, m, cut) for m in metrics for d in pair])
