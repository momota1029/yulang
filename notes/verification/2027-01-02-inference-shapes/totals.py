"""Aggregate the two passes separately. Validate distances and DFS accounting."""
import csv
from pathlib import Path
import sys

data = list(csv.DictReader(Path(sys.argv[1]).open()))
assert len(data) == 86
assert [r["file"] for r in data[:43]] == [r["file"] for r in data[43:]]
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["event", "first_check", "second_check"])
columns = list(data[0])[3:]
totals = []
for n in ("0", "1"):
    rows = [r for r in data if r["pass"] == n]
    assert len(rows) == 43
    for row in rows:
        d = {k: int(row[k]) for k in columns}
        assert d["roots"] == sum(d[k] for k in ("d0", "d1", "d2", "d3", "d4plus"))
        assert d["hops"] >= d["d1"] + 2*d["d2"] + 3*d["d3"] + 4*d["d4plus"]
        assert d["dirty_cells"] <= d["cells"] - d["shallow_cells"]
        assert d["visited"] == d["starts"] + d["descents"]
    total = {k: sum(int(r[k]) for r in rows) for k in columns}
    total["unions"] = sum(total[k] for k in ("free_free", "free_known", "known_free", "known_known"))
    total["same"] = total["equations"] - total["unions"]
    total["root_reads"] = total["roots"] + total["hops"]
    total["compress_reads"] = total["cells"] + total["links"]
    totals.append(total)
for key in totals[0]:
    out.writerow([key, *(d[key] for d in totals)])
