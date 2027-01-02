"""Check shared inputs and digests, include every warm-up in correctness checks."""
import csv
import json
from collections import Counter
from pathlib import Path

base = Path(__file__).resolve().parent


def read(folder, name):
    with (folder / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


second = base / "target"
third = base / "inline"
for file in base.glob("*.tsv"):
    assert file.read_bytes() == (second / file.name).read_bytes()
for a, b in zip(read(base, "paths"), read(second, "paths"), strict=True):
    for k in ("case", "steps", "jumps", "dispatch", "before_sha256"):
        assert a[k] == b[k], (k, a, b)

digests = {}
pdfs = {}
for folder in (base, second, third):
    for key in ("counts", "costs", "edges"):
        def baseline(x):
            return [r for r in read(x, key) if r["version"] == "before"]
        assert baseline(base) == baseline(folder)
    assert read(folder, "records") == read(base, "records")
    for tag in ["wall"] + ([] if folder == third else ["extended"]):
        for row in read(folder, tag):
            if row["version"] != "typst":
                digest = row["pdf_sha256"]
                assert pdfs.setdefault(row["case"], digest) == digest
    tags = ["pilot", "from-before", "from-after"]
    for tag in tags + ([] if folder == third else ["short-before", "short-after"]):
        for r in read(folder, tag):
            assert digests.setdefault((r["case"],r["calls"]),r["digest"]) == r["digest"]

sequences = Counter()
for r in read(base, "sequences"):
    entries = json.loads(r["literals"])
    size = len(entries)
    distinct = len(set(entries))
    assert size == int(r["length"]) >= 2 and distinct == int(r["distinct"])
    for k, value in [("repeated", size-1), ("duplicate", size-distinct), ("new_candidate", distinct-1),
                     ("long_groups", int(size>=4)), ("long_tests", size if size>=4 else 0)]:
        sequences[r["case"], k] += int(r["count"]) * value
for r in read(base, "operands"):
    for k in ("repeated", "duplicate", "new_candidate", "long_groups", "long_tests"):
        assert sequences[r["case"], k] == int(r[k])
    assert int(r["cell_literal"]) == int(r["groups"]) + int(r["repeated"])
print("Verified shared profiles, output digests and literal sequences.")
