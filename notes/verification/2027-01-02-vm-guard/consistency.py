"""Cross-check saved measurements from the three trials on the same baseline."""
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])


def rows(path, name):
    with (path / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


for path in (root, root / "initial", root / "bit"):
    for case in ("math", "paper"):
        pdf, = {r["pdf_sha256"] for p in (root, path)
                for r in rows(p, "wall") if r["case"] == case and r["version"] != "typst"}
        digest, = {r["digest"] for p in (root, path)
                   for r in rows(p, "pilot") if r["case"] == case}
        for version in ("before", "after"):
            instructions, = [int(r["Ir"]) for r in rows(path, "counts")
                             if r["case"] == case and r["version"] == version and r["group"] == "total"]
            assert instructions == sum(int(r["self_Ir"]) for r in rows(path, "costs")
                                       if r["case"] == case and r["version"] == version)
    for table in ("counts", "costs"):
        assert [r for r in rows(root, table) if r["version"] == "before"] == [
            r for r in rows(path, table) if r["version"] == "before"]
    assert rows(root, "records") == rows(path, "records")
    for f in root.glob("*.tsv"):
        assert f.read_bytes() == (path / f.name).read_bytes(), f.name

assert rows(root, "guards") == rows(root / "bit", "guards")
for a, b in zip(rows(root, "paths"), rows(root / "bit", "paths"), strict=True):
    assert all(a[key] == b[key] for key in a if key not in ("forwarded", "remaining", "longest"))
    for path, row in [(root, a), (root / "bit", b)]:
        chains = [r for r in rows(path, "chains") if r["case"] == row["case"]]
        assert all(int(c["length"]) * int(c["runs"]) == int(c["targets"]) for c in chains)
        assert max((int(c["length"]) for c in chains), default=0) == int(row["longest"])
        assert sum(int(c["targets"]) for c in chains) == int(row["forwarded"])
        print(path.name, row["case"], "targets in chains of at least two",
              sum(int(c["targets"]) for c in chains if int(c["length"]) >= 2))
