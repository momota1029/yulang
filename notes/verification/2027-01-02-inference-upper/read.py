"""Count visits per pass, without sharing IDs between checkpoints or graphs."""
from collections import Counter
import csv
from pathlib import Path
import sys

phases = ("initial", "resume", "ordered")
kinds = ("same", "extended", "tightened", "fresh", "replaced")
fields = ("passes empty caps queued seeds visits terminal rereads edges rewrites "
          "writes first equal single single_first continued").split()
cases = {}
case = None
left = 0
for line in Path(sys.argv[1]).open():
    tag, *args = line.split()
    if tag == "CASE":
        case, = args
        assert case not in cases
        cases[case] = {k: Counter() for k in phases + kinds}
    elif tag == "END":
        assert left == 0
        case = None
    elif case is None:
        continue
    elif tag == "P":
        assert left == 0
        phase, seeds, extra = args
        row = cases[case][phase]
        row["passes"] += 1
        row["empty"] += int(seeds) == 0
        row["seeds"] += int(seeds)
        row["queued" if phase == "resume" else "caps"] += int(extra)
        seen = set()
        first_targets = set()
    elif tag == "S":
        assert phase == "resume"
        kind, n, due, prefix = args
        c = cases[case][kind]
        c["seeds"] += 1
        c["edges"] += int(n)
        c["prefix"] += int(prefix)
        c["due"] += int(due)
        c["settled"] += int(due) == 0
    elif tag == "V":
        assert left == 0
        i, degree = map(int, args)
        left = degree
        row["visits"] += 1
        row["terminal"] += degree == 0
        row["single"] += degree == 1
        row["continued"] += i in first_targets and degree > 0
        first_targets.discard(i)
        repeated = i in seen
        seen.add(i)
        row["rereads"] += degree if repeated else 0
    elif tag == "E":
        left -= 1
        j, write, equal, first = map(int, args)
        row["edges"] += 1
        row["writes"] += write
        row["rewrites"] += write if repeated else 0
        row["first"] += first
        row["equal"] += equal
        if degree == 1 and first:
            row["single_first"] += 1
            first_targets.add(j)
    else:
        raise ValueError(line)

assert case is None and len(cases) == 43
cases["total"] = {k: sum((d[k] for d in cases.values()), Counter()) for k in phases + kinds}
out = Path(sys.argv[2])
out.mkdir()
for name, groups, columns in (("passes", phases, fields),
                              ("seeds", kinds, "seeds settled edges prefix due".split())):
    with (out / (name + ".csv")).open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["case", "kind", *columns])
        for key, d in cases.items():
            assert sum(d[k]["seeds"] for k in kinds) == d["resume"]["seeds"]
            for group in groups:
                writer.writerow([key, group, *(d[group][c] for c in columns)])
