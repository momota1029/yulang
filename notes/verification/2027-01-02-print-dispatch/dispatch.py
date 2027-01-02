"""Count dispatches in the unbundled debug script, not elapsed time."""
from collections import Counter
import csv
from pathlib import Path
import sys

d = Path(sys.argv[1])
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(("case", "category", "operation", "sites", "visited", "dispatches"))
for case in ("math", "paper", "rows", "fit"):
    lines = (d / (case + ".trace")).read_text().splitlines()
    tape = [s.split() for s in lines[1:]]
    assert lines[0] == f"session {len(tape)}"
    sites = Counter()
    hits = Counter()
    visited = Counter()

    def add(category, key):
        sites[category, key] += 1
        hits[category, key] += count
        visited[category, key] += int(count > 0)

    for pc, (n, op, *args) in enumerate(tape):
        count = int(n)
        add("step", op)
        if op == "Binary":
            add("binary", args[1])
        if op not in ("Assign", "Binary") or pc + 1 == len(tape):
            continue
        branch = tape[pc + 1]
        if branch[1:3] != ["Unless", args[0]]:
            continue
        if op == "Binary":
            add("before_unless", "binary")
        elif args[1] == "-":
            add("before_unless", "copy")
        else:
            add("before_unless", "conditional")
            if args[2:] == ["true", "false"]:
                add("conditional", "not")
            elif args[2] == "false" and args[3].startswith("r"):
                add("conditional", "false_or_cell")
            elif args[2] == "true" and args[3].startswith("r"):
                add("conditional", "true_or_cell")
            else:
                add("conditional", "other")
    for key in sorted(sites):
        out.writerow((case, *key, sites[key], visited[key], hits[key]))
