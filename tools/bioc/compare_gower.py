#!/usr/bin/env python3
"""Check typed Gower terms against cluster::daisy and exact masked pair means."""

import argparse
from fractions import Fraction
import itertools
import json
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run

HEADER = """use std::stats::dataframe::*
use std::stats::gower::*
use std::stats::distance::*
my number(x:opt float) =
    case x:
        nil -> -1.0
        just v -> v
my report(s:gower_space) = say: s.gower_condensed.map number
"""
ORDER = 'gower_ordered 5 ["S","M","L","XL"]'


def column(kind, name, items):
    hidden = {"int": -77, "float": -88.0, "str": "hidden", "bool": True}[kind]
    payload = [hidden if x is None else x for x in items]
    mask = [x is not None for x in items]
    return f'masked_{kind}_column "{name}" {literal(payload)} {literal(mask)}'


def r_program(case):
    kinds = ["float", "int", "str", "bool", "int", "str", "int", "float", "int"]
    terms = [
        "gower_numeric 0", "gower_numeric 1", "gower_nominal 2", "gower_asymmetric 3",
        "gower_symmetric 4", ORDER, "gower_rank 6", "gower_logratio 7", "gower_numeric 8",
    ]
    columns = [column(kind, name, data)
               for kind, (name, data) in zip(kinds, case["values"].items(), strict=True)]
    weighted = [f"gower_weight {w}.0 ({t})" for w, t in zip(case["weights"], terms, strict=True)]
    return HEADER + f"""my d = dataframe [{",".join(columns)}]
report: gower_at [0,1,2,3] d
report: gower_by [{",".join(weighted)}] d
report: gower_at [3] d
report: gower_by [{ORDER}] d
report: gower_by [gower_rank 6] d
report: gower_by [gower_logratio 7] d
"""


def exact(args):
    # Every stratum of the Cartesian product occurs, including a row with
    # no observed values. No float conversion before subtracting offsets.
    offset = 2 ** 1165
    grid = list(itertools.product([None, offset, offset + 1, offset + 6],
                                  [None, False, True], [None, "B", "C"]))
    xs, ys, zs = zip(*grid)
    a = column("int", "q", xs)
    b = column("bool", "on", ys)
    c = column("str", "g", zs)
    program = HEADER + rf"""my d = dataframe [{a},{b},{c}]
my s = gower_by [gower_weight 3.0 (gower_numeric 0),
    gower_weight 7.0 (gower_asymmetric 1),gower_weight 5.0 (gower_nominal 2)] d
report s
my matrix = s.gower_matrix
my entries i = matrix[i].map number
say: (0..<d.nrows).map entries
my compare i j = gower_details i j s
my counts i = (0..<d.nrows).map: \j -> (compare i j).count
say: (0..<d.nrows).map counts
"""

    def entry(i, j):
        x, y, z = grid[i]
        a, b, c = grid[j]
        usable = []
        if x is not None and a is not None:
            usable.append((3, Fraction(abs(x-a), 6)))
        if y is not None and b is not None and (y or b):
            usable.append((7, int(y != b)))
        if z is not None and c is not None:
            usable.append((5, int(z != c)))
        den = sum(w for w, _ in usable)
        score = sum(w*q for w, q in usable)
        value = 0.0 if i == j else float(Fraction(score, den)) if den else -1.0
        return value, len(usable)

    ids = range(len(grid))
    pairs = [entry(i, j)[0] for i, j in itertools.combinations(ids, 2)]
    matrix = [[entry(i, j)[0] for j in ids] for i in ids]
    counts = [[entry(i, j)[1] for j in ids] for i in ids]
    out = run(args, "gower_exact", program)
    close("exact masked means", out, [pairs, matrix, counts])
    print(f"{len(pairs)} pairs and {len(grid)**2} matrix entries and counts matched exact means")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    data = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_gower.R"], timeout=180
    ))
    total = missing = 0
    for index, case in enumerate(data["cases"]):
        name = f"gower_{index:02d}"
        out = run(args, name, r_program(case))
        close(name, out, case["outputs"])
        total += sum(map(len, out))
        missing += sum(row.count(-1) for row in out)
    print(f"{total} pairs including {missing} undefined matched cluster {data['cluster'][0]} daisy")
    exact(args)


if __name__ == "__main__":
    main()
