"""Recompute the visit totals and read the paired observations."""
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-28-body-storage"))
from report import compare, timings


def visits(path):
    full, saved = [], []
    for line in path.read_text().splitlines():
        kind, *counts = line.split()
        if kind == "REUSE":
            old, partial = map(int, counts)
            assert 0 < partial <= old
            saved.append(old - partial)
        elif kind == "FULL":
            full.append(int(counts[0]))
    print(path.name, len(full), "queries,", len(saved), "hits")
    print(f"  {sum(full):,} → {sum(full) - sum(saved):,} ({-100 * sum(saved) / sum(full):+.2f}%)")


def paired(root):
    earlier = {}
    for start in (0, 1):
        path = root / f"times-{start}.jsonl"
        entries = list(map(json.loads, path.read_text().splitlines()))
        assert [(e["task"], e["mode"]) for e in entries] == [
            ("paths", "compile"), ("graphics", "compile")]
        for e in entries:
            if start:
                old = earlier[e["task"]]
                assert old["sha256"] == e["sha256"] and old["bytes"] == e["bytes"]
                assert old["ns"][0]["first"] != e["ns"][0]["first"]
            earlier[e["task"]] = e
        timings(path)


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else here
    for path in sorted(root.glob("*-walks.txt")):
        visits(path)
    for name in ("gate", "inline", "reuse", "integrated", "profile"):
        if (path := root / (name + ".jsonl")).exists():
            compare(path)
    if (root / "times-0.jsonl").exists():
        paired(root)
