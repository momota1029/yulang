"""Compare exactly the same selection driver and both inspection boundaries."""
import csv
from pathlib import Path
import sys

raw, out = map(Path, sys.argv[1:])
out.mkdir(exist_ok=True)
columns = ("entry", "entry_units", "total", "total_units")
stages = ("bodies", "solves", "ports", "checks", "snapshots")


def load(side):
    rows = {}
    with (raw / f"{side}.csv").open() as f:
        for row in csv.DictReader(f):
            key = row["case"], row["target"], row["stage"]
            assert key not in rows
            data = tuple(int(row[k]) for k in columns)
            assert data[0] <= data[2] and data[1] <= data[3]
            rows[key] = data
    return rows


before, after = map(load, ("control", "final"))
assert before.keys() == after.keys()
cases = list(dict.fromkeys((case, target) for case, target, stage in before))
assert len(cases) == 68 and len(before) == 68 * 50
generated = [f"{name}{n:03}" for name in ("all", "body", "list", "one", "owners")
             for n in (1, 8, 32, 128, 512)]
assert [name for name, _ in cases[43:]] == generated
assert len(set(case for case, _ in cases)) == 68
fixed = set(cases[:43])
print("Changed fixed cases", sorted({case for case, t, stage in before
                                    if (case, t) in fixed and before[case,t,stage] != after[case,t,stage]}))
with (out / "counts.csv").open("w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(["case", "target", "stage"] + [f"{side}_{c}" for side in ("control", "final") for c in columns])
    for stage in stages:
        def totals(table):
            return [sum(table[name, t, stage][k] for name, t in fixed) for k in range(4)]
        writer.writerow(["fixed", "all", stage, *totals(before), *totals(after)])
    for case, target in cases:
        for stage in stages:
            key = case, target, stage
            writer.writerow([*key, *before[key], *after[key]])
