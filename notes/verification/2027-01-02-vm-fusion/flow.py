"""Count actual consecutive dispatches, retaining guard and batch widths."""
from collections import Counter
from pathlib import Path
import csv
import itertools
import struct
import sys

root = Path(sys.argv[1])
out = Path(sys.argv[2])


def pairs(case):
    header, *lines = (root / (case + ".trace")).read_text().splitlines()
    assert header == f"session {len(lines)}"
    code = [s.split() for s in lines]
    order = [i for i, in struct.iter_unpack("<I", (root / (case + ".pc")).read_bytes())]
    counts = Counter(order)
    assert all(int(s[0]) == counts[i] for i, s in enumerate(code))
    edges = Counter(itertools.pairwise(order))
    if order:
        edges[order[-1],len(code)] += 1
    code.append(["0","End"])
    summary, windows = Counter(), Counter()
    shape = {}
    for (i, j), n in edges.items():
        _, op, *args = code[i]
        _, following, *other = code[j]
        width = 1
        if op == "Rows":
            width = int(args[0])
        elif op == "Pairs":
            width = int(args[1])
        kind = op
        relation = "-"
        if op in ("Assign","Binary"):
            dest = args[0]
            if op == "Assign":
                kind = "Copy" if args[1] == "-" else "Choose"
            if code[i+1][1:3] == ["Unless", dest]:
                kind += "Guard"
                width += 1
            if following == "Assign":
                if other[1] == dest:
                    relation = "test"
                elif dest in other[2:]:
                    relation = "copy" if other[1] == "-" else "arm"
            elif following == "Binary" and dest in other[2:]:
                relation = "operand"
            elif following == "Unless" and other[0] == dest:
                relation = "guard"
        if following == "Assign":
            following = "Copy" if other[1] == "-" else "Choose"
        edge = "adjacent" if j == i+width else "transfer"
        summary[kind,following,edge,relation] += n
        shape[i] = (kind, i+width)
    assert sum(summary.values()) == len(order)
    for (i,j,k), n in Counter(zip(order,order[1:],order[2:])).items():
        a, end = shape[i]
        b, next_end = shape[j]
        c, _ = shape[k]
        windows[a,b,c,"adjacent" if end == j and next_end == k else "transfer"] += n
    for key, n in summary.most_common():
        transitions.writerow([case,*key,n])
    for key, n in windows.most_common():
        triples.writerow([case,*key,n])


with (out/"pairs.csv").open("w") as p, (out/"triples.csv").open("w") as t:
    transitions = csv.writer(p, lineterminator="\n")
    transitions.writerow("case op next edge relation count".split())
    triples = csv.writer(t, lineterminator="\n")
    triples.writerow("case op second third edge count".split())
    for case in ("math","paper","rows","fit","tiers"):
        pairs(case)
