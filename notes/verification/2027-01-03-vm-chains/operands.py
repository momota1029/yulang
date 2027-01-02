"""Repeated literal comparisons in observed scalar instruction sequences."""
from collections import Counter
from pathlib import Path
import csv
import json
import struct
import sys

root, out = map(Path, sys.argv[1:])


def measure(name, rows, sequences):
    has_text = name in ("math", "paper")
    folder = root / ("text" if has_text else "access-before")
    lines = (folder / (name + ".trace")).read_text().splitlines()
    code = [line.split()[1:] for line in lines[1:]]
    assert lines[0] == f"session {len(code)}"
    runs = Counter()
    binary = eq = 0
    cell = None
    pattern = []
    for pc, in struct.iter_unpack("<I", (folder / (name + ".pc")).read_bytes()):
        op = code[pc & 0x7fffffff]
        test = None
        if op[0] == "Binary":
            binary += 1
            if op[2] == "TextEq":
                eq += 1
                x, y = op[3:]
                if y.startswith("text") and x.startswith("r"):
                    test, value = x, y
                if x.startswith("text") and y.startswith("r"):
                    test, value = y, x
        if test is not None:
            if cell != test:
                if pattern:
                    runs[tuple(pattern)] += 1
                cell, pattern = test, []
            if has_text:
                value = bytes.fromhex(value.split(":")[1]).decode()
            pattern.append(value)
        if op[0] in ("Unless", "Jump"):
            continue
        if op[0] in ("Assign", "Binary") and op[1] != cell:
            continue
        if pattern:
            runs[tuple(pattern)] += 1
        cell, pattern = None, []
    if pattern:
        runs[tuple(pattern)] += 1
    total = sum(n*len(k) for k,n in runs.items())
    assert total <= eq <= binary
    if not has_text:
        assert total == runs.total()
    distinct = sum(n*len(set(k)) for k,n in runs.items())
    rows.writerow([name, binary, eq, total, runs.total(), total-runs.total(),
                   sum(n for k,n in runs.items() if len(k) >= 4),
                   sum(n*len(k) for k,n in runs.items() if len(k) >= 4),
                   max(map(len, runs), default=0), total-distinct, distinct-runs.total()])
    for k, n in runs.most_common():
        if len(k) >= 2:
            sequences.writerow([name, n, len(k), len(set(k)), json.dumps(k, ensure_ascii=False)])


with (out/"operands.csv").open("w") as f, (out/"sequences.csv").open("w") as g:
    rows, sequences = [csv.writer(file, lineterminator="\n") for file in (f, g)]
    rows.writerow(("case binary text_eq cell_literal groups repeated long_groups long_tests "
                   "longest duplicate new_candidate").split())
    sequences.writerow("case count length distinct literals".split())
    for name in ["math", "paper", "rows", "fit", "tiers"]:
        measure(name, rows, sequences)
