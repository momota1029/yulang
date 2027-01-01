"""Sum the per-check costs, then report changes within each matched pair."""
import json
from pathlib import Path
from statistics import median
import sys


def show(xs):
    return f"{median(xs):.3f} [{min(xs):.3f}, {max(xs):.3f}]"


for path in sys.argv[1:]:
    rows = [json.loads(s) for s in Path(path).read_text().splitlines()]
    names = list(dict.fromkeys(r["case"] for r in rows))
    builds = {r["build"] for r in rows}
    data = {(r["sample"], r["build"], r["case"]): r for r in rows}
    n = max(r["sample"] for r in rows)
    assert len(names) == 21 and names[5:7] == ["examples", "scripts"] and names[20] == "shared32"
    assert len({r["cpu"] for r in rows}) == 1 and len(rows) == len(data) == 21 * len(builds) * (1+n)
    print(Path(path).name)
    for label, cases in [("main43", names[:20]), ("other40", names[3:20]),
                         ("except42", [k for k in names[:20] if k != "regression"]),
                         ("examples26", names[:6]), ("real30", names[:7]),
                         ("generated13", names[7:20]), *((k, [k]) for k in names)]:
        for metric in ["entry_ns", "cpu_ns"]:
            def total(i, side):
                group = [data[i, side, k] for k in cases]
                return sum(r[metric] / r["count"] for r in group) / 1e6
            for compare in sorted(builds - {"baseline"}):
                old, new = [[total(i, side) for i in range(1, n + 1)] for side in ("baseline", compare)]
                ratios = [100 * (y / x - 1) for x, y in zip(old, new)]
                print(label, metric, compare, show(old), show(new), show(ratios))
