"""Read saved paired timings. All batches use the count recorded in the worker output."""
from pathlib import Path
from statistics import median
import csv
import json
import sys

root = Path(sys.argv[1])
for table in ("first", "final"):
    values = {}
    cases = []
    for line in (root / f"{table}.jsonl").read_text().splitlines():
        row = json.loads(line)
        case = row["case"]
        if case not in cases:
            cases.append(case)
        key = case, row["sample"], row["build"]
        assert key not in values
        values[key] = row
    assert len(values) == len(cases) * 6 * 2
    assert len(cases) == (3 if table == "first" else 27)
    groups = [("new threads", cases[-3:]), *((n, [n]) for n in cases[-3:])]
    if table == "final":
        groups += [("suite43", cases[:20]), ("warm3", cases[:3]), ("other40", cases[3:20])]
    for label, group in groups:
        for clock in ("wall_ns", "cpu_ns"):
            old, new = [
                [sum(values[n, i, side][clock] / values[n, i, side]["count"] for n in group) / 1e6
                 for i in range(1, 6)]
                for side in ["baseline", "candidate"]
            ]
            delta = [100 * (y / x - 1) for x, y in zip(old, new)]
            print(table, label, clock, f"{median(old):.2f} {median(new):.2f}",
                  f"{median(delta):+.2f} [{min(delta):+.2f}, {max(delta):+.2f}]", sum(d < 0 for d in delta))
    for case in cases[:3]:
        print(table, "sample 0", case, [round(values[case, 0, side]["wall_ns"] / 1e6, 2)
              for side in ("baseline", "candidate")])

def read(name):
    with (root / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


for candidate in ("final", "compact"):
    print("allocations", candidate)
    old, new = map(read, ("control", candidate))
    assert len(old) == len(new) == 47
    assert all((a['case'], a['stage']) == (b['case'], b['stage']) for a,b in zip(old,new))
    for selection in (slice(0,3), slice(3,46), slice(3,6), slice(6,46)):
        for k in ("events", "units"):
            a, b = [sum(int(r[k]) for r in rows[selection]) for rows in (old,new)]
            print(selection, k, a, b, b-a, f"{(b/a-1)*100:+.3f}%")
