"""Attribute events once to the innermost component, or global if none.

A fresh input resets the set of successful syntax representatives. The
representative is fs[0].body, not a semantic identity or the full SCC.
A component can export schemes even if its enclosing component does not.
"""

import argparse
from collections import Counter
import csv
import sys

ARITY = dict(A=1, E=0, G=5, C=7, B=4, F=0, H=2, I=0, U=1, D=2, S=1, K=2, P=0, N=1)
GROUPS = ("first", "repeat", "no_export", "global")
FIELDS = "C I P U1 U0 no_U B D N S K Kprobe Ksize Kprobe_size Nsize F H G".split()
# (C, I, P, U1, U0) in the complete 43-input survey.
REFERENCE = {
    "first": (8316, 18717, 405690, 8316, 0),
    "repeat": (409, 710, 20128, 409, 0),
    "no_export": (3579, 5205, 114397, 0, 152),
    "global": (0, 1981, 27700, 0, 0),
}


def classify(attempts, outside):
    # Entry order, including nested components. Only U 1 consumes "first".
    result = {k: Counter() for k in GROUPS}
    result["global"] = outside
    seen = set()
    for representative, costs in attempts:
        if costs["U1"]:
            key = "repeat" if representative in seen else "first"
            seen.add(representative)
        else:
            key = "no_export"
            costs["no_U"] = 1 - costs["U0"]
        result[key].update(costs)
    return result


def inputs(lines):
    stack = []
    name = None
    for number, line in enumerate(lines, 1):
        fields = line.split()
        if not fields or ARITY.get(fields[0]) != len(fields) - 1:
            raise ValueError(f"unknown event at line {number}: {line!r}")
        op, *args = fields
        if op == "A":
            if stack:
                raise ValueError(f"unclosed input before line {number}")
            name = args[0]
            outside = current = Counter()
            attempts = []
        elif not stack:
            raise ValueError(f"event outside an input at line {number}")

        if op == "E":
            scope, current = stack.pop()
            if scope == "A":
                yield name, classify(attempts, outside)
            continue
        if op in ("A", "G", "C", "B"):
            stack.append((op, current))
            if op == "C":
                current = Counter()
                attempts.append((int(args[0]), current))

        if op == "U":
            if (stack[-1][0] != "C" or args[0] not in ("0", "1")
                    or current["U1"] or current["U0"]):
                raise ValueError(f"invalid component return at line {number}")
            current["U" + args[0]] += 1
        else:
            current[op] += 1
            if op in ("N", "K"):
                current[op + "size"] += int(args[0])
            if op == "K" and args[1] == "1":
                current["Kprobe"] += 1
                current["Kprobe_size"] += int(args[0])
    if stack or name is None:
        raise ValueError("empty or incomplete survey")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=argparse.FileType("r", encoding="utf-8"))
    parser.add_argument("--inputs", action="store_true", help="also emit per-input counts")
    parser.add_argument("--reference", action="store_true", help="require the e5ad35f2df totals")
    args = parser.parse_args()
    totals = {k: Counter() for k in GROUPS}
    with args.log:
        reports = list(inputs(args.log))
    for _, report in reports:
        for key in GROUPS:
            totals[key].update(report[key])
    if args.reference:
        if len(reports) != 43:
            parser.error(f"expected 43 inputs, saw {len(reports)}")
        for key, expected in REFERENCE.items():
            actual = tuple(totals[key][f] for f in ("C", "I", "P", "U1", "U0"))
            if actual != expected:
                parser.error(f"{key}: expected {expected}, saw {actual}")

    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["input", "scope", *FIELDS])
    if not args.inputs:
        reports.clear()
    for name, report in [*reports, ("all", totals)]:
        for key, costs in [*report.items(), ("total", sum(report.values(), Counter()))]:
            writer.writerow([name, key, *(costs[field] for field in FIELDS)])


if __name__ == "__main__":
    main()
