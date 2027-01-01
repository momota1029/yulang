"""Check source entry coverage and reconcile composed edges."""
import csv
from pathlib import Path
import sys

where = Path(sys.argv[1])


def read(name):
    with (where / (name + ".tsv")).open() as f:
        rows = csv.reader(f, delimiter="\t")
        cases = next(rows)[2:]
        counts = {}
        for op, total, *values in rows:
            assert len(cases) == len(values)
            counts[op] = list(map(int, values))
            assert sum(counts[op]) == int(total)
    assert counts["End"] == [1] * len(cases)
    return cases, counts


cases, before = read("old")
labels, after = read("new")
assert cases == labels and len(cases) == 75
ops = {op for op in before if not op.startswith("+")}
assert len(ops) == 50 and ops == {op for op in after if not op.startswith("+")}
assert len(set(after["+source_bytes"])) == len(set(after["+block_bytes"])) == 1
print("case", "entries_old", "entries_new", "caller", "delimiter", "branch", "jump",
      "static_blocks", "source_bytes", "graph_bytes", sep="\t")
for i, name in enumerate(cases):
    totals = [sum(c[op][i] for op in ops) for c in (before, after)]
    edges = [after.get("+" + k, [0] * len(cases))[i]
             for k in ("Caller", "Delimiter", "branch", "jump")]
    n = after["+blocks"][i]
    print(name, *totals, *edges, n, n * after["+source_bytes"][i], n * after["+block_bytes"][i],
          sep="\t")
