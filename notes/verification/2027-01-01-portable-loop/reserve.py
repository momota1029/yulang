"""Compare first-run allocations with identical loop handling."""
import csv
from pathlib import Path
import sys


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


before, after = map(Path, sys.argv[1:])
print("group", "case", "code", "registers", "requests_before", "requests_after",
      "reallocs_before", "reallocs_after", "bytes_delta", "peak_delta", sep="\t")
for group in ("paths", "cases", "streams", "examples"):
    data = group + ".tsv"
    observed = group + "-registers.tsv"
    state = rows(before / observed)
    assert state == rows(after / observed)
    for r, a, b in zip(state, rows(before / data), rows(after / data), strict=True):
        assert r["case"] == a["case"] == b["case"]
        assert a["result"] == b["result"]
        print(group, r["case"], r["code"], r["registers"], a["requests"], b["requests"],
              a["reallocs"], b["reallocs"], int(b["bytes"]) - int(a["bytes"]),
              int(b["peak"]) - int(a["peak"]), sep="\t")
