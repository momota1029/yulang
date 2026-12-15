"""Summarize successful triples. Retain every sample, including warmups, in the input."""
from collections import defaultdict
import csv
import json
from pathlib import Path
from statistics import median
import sys

PHASES = "front ordered general open closed link display evidence".split()
COUNTS = "require flow include emit edge bound resolve premise lookup".split()


def check_model(variant, row):
    """Check child lookups, not a wall-time bound. See README for the extra pass."""
    n = row["leaves"]
    assert n > 0 and n.bit_count() == 1
    closed = 0
    extra = 0
    if "infer" in variant:
        # Each format visits both children of every group in every
        # subtree. Sum (subtree leaves - 1) over non-leaves.
        groups = (n * (n - 1) // 2 if variant.startswith("chain-")
                  else n * (n.bit_length() - 2) + 1)
        closed = 4 * groups
        if row["type_chars"]:
            extra = 4 * (n - 1)
    resolve, _, lookup = row["stats"]["constraints"][6:]
    if variant == "entry" and row["round"] > 0:
        counts = dict(zip(COUNTS, row["stats"]["constraints"], strict=True))
        observed = counts["flow"], counts["include"], counts["bound"]
        if observed != (13 * n + 79, 11 * n + 36, 12 * n + 1):
            raise ValueError((variant, n, observed))
    if lookup != closed + extra:
        raise ValueError((variant, n, lookup, closed, extra))
    if "infer" not in variant and resolve != (0 if variant == "algebra" else 2):
        raise ValueError((variant, n, resolve))


def summarize(path, check_model_counts=False):
    groups = defaultdict(list)
    for line in path.read_text().splitlines():
        row = json.loads(line)
        if "error" in row:
            print(path.stem, row, file=sys.stderr)
            continue
        if check_model_counts:
            check_model(path.stem, row)
        groups[row["leaves"]].append(row)
    previous = None
    for size, group in groups.items():
        if [r["round"] for r in group] != [0, 1, 2, 3]:
            print("incomplete", path.stem, size, len(group), file=sys.stderr)
            continue
        samples = group[1:]
        out = dict(variant=path.stem, leaves=size)
        for field in ("bytes", "type_chars", "words"):
            [out[field]] = {r[field] for r in group}
        for field in ("inspect_ns", "run_ns"):
            values = [r[field] for r in samples]
            out[field] = median(values)
            out[field + "_min"] = min(values)
            out[field + "_max"] = max(values)
        out["ratio"] = round(out["inspect_ns"] / previous, 3) if previous else ""
        previous = out["inspect_ns"]
        out["series_peak_kib"] = max(r["peak_kib"] for r in group)
        for i, phase in enumerate(PHASES):
            out[phase + "_ns"] = median(r["stats"]["ns"][i] for r in samples)
        for i, counter in enumerate(COUNTS):
            out[counter] = median(r["stats"]["constraints"][i] for r in samples)
        yield out


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-model", action="store_true")
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    writer = None
    for file in args.files:
        for row in summarize(file, args.check_model):
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=row.keys(), lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
