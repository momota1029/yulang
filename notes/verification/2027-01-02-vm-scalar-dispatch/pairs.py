"""Summarize actually consumed instructions, including the next test of a result."""
from collections import Counter
from pathlib import Path
import csv
import struct
import sys

d = Path(sys.argv[1])
rows = csv.writer(sys.stdout, lineterminator="\n")
rows.writerow("case producer consumer hits".split())
sites = []
for case in ("math", "paper", "rows", "fit"):
    header, *lines = (d / f"{case}.trace").read_text().splitlines()
    assert header == f"session {len(lines)}"
    steps = [s.split() for s in lines]
    order = [i for i, in struct.iter_unpack("<I", (d / f"{case}.pc").read_bytes())]
    counts = Counter(order)
    assert all(int(s[0]) == counts[i] for i, s in enumerate(steps))
    # Static sites and field totals for grouped scalar selections.
    # A following group of the same width need not read this group's fields.
    selected = {}
    for pc, (hits, op, *args) in enumerate(steps):
        if op == "Rows" or (op == "Pairs" and args[3] == "false"):
            width = int(args[1] if op == "Pairs" else args[0])
            if counts[pc]:
                selected[pc] = width
    same = Counter()
    transitions = Counter()
    for (i, j), n in Counter(zip(order, order[1:] + [None])).items():
        if i in selected and selected.get(j) == selected[i]:
            same[i] += n
        _, op, *args = steps[i]
        if op not in ("Binary", "Assign"):
            transitions[op, "any"] += n
            continue
        dest, kind, a, b = args
        shape = "copy" if kind == "-" else "conditional"
        if op == "Binary":
            shape = kind + "_" + "_".join("cell" if s.startswith("r") and s != "rat"
                                           else "literal" for s in [a, b])
        if i+1 < len(steps) and steps[i+1][1:3] == ["Unless", dest]:
            # A forward branch after the write can also jump to PC+2.
            consumer = "immediate_guard"
        elif j is None:
            consumer = "end"
        else:
            _, consumer, *inputs = steps[j]
            if consumer == "Assign" and inputs[1] == dest:
                consumer = "choose_on_result"
            elif consumer in ("Assign", "Binary") and dest in inputs[2:]:
                consumer = "result_operand"
        transitions[shape, consumer] += n
    assert sum(transitions.values()) == len(order)
    for (producer, consumer), n in sorted(transitions.items()):
        rows.writerow([case, producer, consumer, n])

    for pc, width in selected.items():
        sites.append([case, pc, steps[pc][1], width, counts[pc], width * counts[pc], same[pc]])

if len(sys.argv) == 3:
    with Path(sys.argv[2]).open("w") as f:
        table = csv.writer(f, lineterminator="\n")
        table.writerow("case pc op width hits fields next_same_width".split())
        table.writerows(sites)
