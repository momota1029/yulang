"""Check all saved outputs and report paired first vs second runs."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1])


def load(name):
    with (root / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


hashes = {}
for name, count in [("wall", 36), ("intervals", 16)]:
    rows = load(name)
    assert len(rows) == count
    for row in rows:
        if row["version"] != "typst":
            digest = row["pdf_sha256"]
            assert hashes.setdefault(row["case"], digest) == digest
for r in load("records"):
    assert r["before_sha256"] == r["after_sha256"] and r["before_bytes"] == r["after_bytes"]

digests = {}
pairs = defaultdict(dict)
for name, count in [("vm", 396), ("twice", 136)]:
    rows = load(name)
    assert len(rows) == count
    for row in rows:
        case, v = row["case"], row["version"]
        # The hash covers all calls in a sample (normally two for paper).
        key = case, row["calls"]
        assert digests.setdefault(key, row["digest"]) == row["digest"]
        i = int(row["trial"])
        if i and name == "twice":
            pairs[case, v, i][row["engine"]] = int(row["wall_ns"]) / 1e6
for case in ("math", "paper"):
    for v in ("before", "after"):
        observations = [pairs[case, v, i] for i in range(1, 17)]
        gap = [r["first"] - r["second"] for r in observations]
        print(case, v, "first - second (ms)",
              f"{median(gap):.3f} [{min(gap):.3f}, {max(gap):.3f}]",
              f"first slower in {sum(t > 0 for t in gap)}/16")
for doc in ("math", "paper"):
    for version in ("before", "after"):
        data = {r["symbol"]: int(r["inclusive_Ir"]) for r in load("edges")
                if r["case"] == doc and r["version"] == version}
        print(doc, version, "preparation share in callback",
              f'{100 * data["prepare_block"] / data["callback"]:.2f}%')
