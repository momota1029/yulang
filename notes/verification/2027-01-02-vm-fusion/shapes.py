"""Classify the incoming values to a conditional assignment after a write."""
from collections import Counter
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])
table = csv.writer(sys.stdout, lineterminator="\n")
table.writerow("case previous test if_true if_false guard count".split())
for case in ("math","paper","rows","fit","tiers"):
    lines = (root / f"{case}.trace").read_text().splitlines()[1:]
    code = [s.split() for s in lines] + [["0","End"]]
    counts = Counter()
    for pc, (hits, op, *args) in enumerate(code[:-1]):
        if not int(hits) or op not in ("Binary","Assign") or code[pc+1][1] != "Assign":
            continue
        previous = op if op == "Binary" else ("Copy" if args[1] == "-" else "Choose")
        _, _, dest, test, no, yes = code[pc+1]
        def role(v):
            if v == args[0]:
                return "previous"
            if v in ("true", "false", "-"):
                return v
            return "cell" if v[0] == "r" and v != "rat" else "literal"
        guarded = code[pc+2][1:3] == ["Unless",dest]
        counts[previous,role(test),role(yes),role(no),int(guarded)] += int(hits)
    for k, n in counts.most_common():
        table.writerow([case,*k,n])
