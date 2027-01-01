"""Retain per-program counters. Compare equal-weight passes, not batch totals."""
import csv
import json
from collections import Counter
from pathlib import Path
from statistics import median
import sys

root, out = map(Path, sys.argv[1:3])
out.mkdir(parents=True, exist_ok=True)
stages = ("ports", "solves", "solve_ports", "direct", "bodies", "checks", "snapshots")
cuts = ("entry", "total")


def read(build):
    rows = {}
    with (root / f"{build}.csv").open() as f:
        for r in csv.DictReader(f):
            key = (r["case"], r["target"])
            dst = rows.setdefault(key, {})
            stage = r["stage"]
            assert stage not in dst
            dst[stage] = tuple(int(r[k]) for k in cuts)
            if stage == "solves":
                dst["solve_ports"] = tuple(int(r[k+"_units"]) for k in cuts)
    assert len(rows) == 123
    return rows


a, b = read("control"), read("final")
assert list(a) == list(b)
assert len(set(k[0] for k in a)) == len(a)
with (out / "counts.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["case", "target", "cut"] + [s+"_"+k for s in stages for k in ("old", "new")])
    for key in a:
        for i, cut in enumerate(cuts):
            w.writerow([*key, cut] + [side[key][s][i] for s in stages for side in (a, b)])
for name, start, end in [("examples", 0, 26), ("main", 0, 43), ("entry", 43, 82),
                         ("methods", 82, 107), ("orders", 107, 123), ("all", 0, 123)]:
    keys = list(a)[start:end]
    print(name, Counter(k[1] for k in keys))
    for s in stages:
        print(s, *[tuple(sum(side[k][s][i] for k in keys) for i in range(2)) for side in (a, b)])
    for i, cut in enumerate(cuts):
        print(cut, Counter((b[k]["ports"][i] > a[k]["ports"][i]) -
                           (b[k]["ports"][i] < a[k]["ports"][i]) for k in keys))

def show(xs):
    return f"{median(xs):.3f} [{min(xs):.3f}, {max(xs):.3f}]"


def summarize(paired):
    records = [json.loads(line) for line in paired.read_text().splitlines()]
    assert len({r["cpu"] for r in records}) == 1
    assert all(0 < r["entry_ns"] <= r["cpu_ns"] for r in records)
    names = list(dict.fromkeys(r["case"] for r in records))
    assert names[5:7] == ["examples", "scripts"] and names[20] == "shared32"
    assert len(names) in (21, 24)
    samples = 6 if len(names) == 24 else 4
    if len(names) == 24:
        assert names[21:] == ["repeat-" + n for n in names[:3]]
    data = {(r["sample"], r["build"], r["case"]): r for r in records}
    assert len(data) == len(records) == samples * len(names) * 2
    for n in names:
        assert len({r["count"] for r in records if r["case"] == n}) == 1
    (out / paired.name).write_bytes(paired.read_bytes())
    print(paired.name)
    for label, cases in [("examples26", names[:6]), ("real30", names[:7]),
                         ("generated13", names[7:20]), ("main43", names[:20]),
                         *((name, [name]) for name in names)]:
        for metric in ("entry_ns", "cpu_ns"):
            results = []
            for build in ("baseline", "candidate"):
                def elapsed(i, name):
                    row = data[i, build, name]
                    return row[metric] / row["count"] / 1e6
                results.append([sum(elapsed(i, name) for name in cases) for i in range(1, samples)])
            old, new = results
            ratios = [100 * (y / x - 1) for x, y in zip(old, new)]
            print(label, metric, show(old), show(new), show(ratios))


for name in sys.argv[3:] or ["paired.jsonl"]:
    summarize(root / name)
