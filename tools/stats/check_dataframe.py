"""Compare typed columns with an independent, row-by-row Python reference."""

import argparse
import json
import math
import random
import statistics
import subprocess
from pathlib import Path

# Columns 1..4 in left correspond to 4..1 in right. Both start with a row ID.
KEYS = [[1], [2], [3], [4], [1, 3], [4, 2, 3], [3, 1, 2, 4]]
TYPES = ["int", "float", "str", "bool"]
PAD = [0, 0.0, "", False]


def tables():
    rng = random.Random(5719)
    # Collisions for both the left-only and the combined integer index.
    pools = [
        [None, -135, -77, 0, 77, 135, 2**53, 2**53 + 1, -(2**70)],
        [None, -1.25, -0.0, 0.0, 0.125, 1.5, 2.125],
        [None, "", "NA", "a,b", "a", "b,c", "東京", "西"],
        [None, True, False],
    ]
    seed = [
        (2**53, 0.0, "NA", True),
        (2**53 + 1, -0.0, "NA", True),
        (None, -1.25, "", False),
        (0, None, None, None),
    ]

    def make(n):
        rows = seed + [tuple(rng.choice(v) for v in pools) for _ in range(n - len(seed))]
        rng.shuffle(rows)
        return rows

    a = make(38)
    b = make(29)
    # Guarantee duplicates, matches on all columns and partially missing keys.
    a[:4] = seed[:2] + seed[:2]
    b[:4] = seed[:2] * 2
    b[5:11] = a[6:12]
    values = [None if i % 5 < 2 else rng.randrange(-50, 70) / 4 for i in range(len(a))]
    return a, b, values


def column(kind, name, xs, pad):
    data = [pad if x is None else x for x in xs]
    mask = [x is not None for x in xs]
    return f'masked_{kind}_column "{name}" {json.dumps(data, ensure_ascii=False)} {json.dumps(mask)}'


def source(a, b, values):
    def frame(name, rows, indices):
        fields = [f'int_column "{name}id" [..(0..<{len(rows)})]']
        for j in indices:
            fields.append(column(TYPES[j], f"{name}{j}", [row[j] for row in rows], PAD[j]))
        if name == "a":
            fields.append(column("float", "measurement", values, 0.0))
        return f"my {name} = dataframe [" + ",\n    ".join(fields) + "]\n"

    setup = (
        "use std::stats::dataframe::*\nuse std::stats::frame_groups::*\n"
        "use std::stats::frame_join::*\n"
        + frame("a", a, range(4))
        + frame("b", b, reversed(range(4)))
        + f"my keys:list (list int) = {KEYS}\n"
    )
    return setup + r"""
for js in keys:
    my ks = js.map: \j -> 5-j
    my k = builtin::length js
    my direction i = if i == 1: descending js[i] else: ascending js[i]
    my g = a.grouped js
    my s = g.summary 5
    say: g.codes
    say: g.indices
    say: g.sizes
    say: g.counts 5
    say: (s.floats (k+3)).filled (-999.0)
    say: (s.floats (k+4)).filled (-999.0)
    say: ((a.distinct_on js).ints 0).required
    say: a.order_by ((0..<k).map direction)
    my inner = a.join_inner js ks b
    my lhs = a.join_left js ks b
    my full = a.join_full js ks b
    say: (inner.ints 0).required
    say: (inner.ints a.ncols).required
    say: (lhs.ints 0).required
    say: (lhs.ints a.ncols).filled (-1)
    say: (full.ints 0).filled (-1)
    say: (full.ints a.ncols).filled (-1)
    say: (full.ints 1).filled (-1111)
    say: (full.floats 2).filled (-1111.0)
    say: (full.strings 3).present
    say: (full.strings 3).filled "∅"
    say: (full.bools 4).present
    say: (full.bools 4).filled false
    say: ((a.join_semi js ks b).ints 0).required
    say: ((a.join_anti js ks b).ints 0).required
"""


def reference(a, b, values, js):
    def key(row):
        return tuple(row[j - 1] for j in js)

    groups = {}
    for i, row in enumerate(a):
        groups.setdefault(key(row), []).append(i)
    codes = {v: i for i, v in enumerate(groups)}
    samples = [[values[i] for i in ids if values[i] is not None] for ids in groups.values()]
    yield "codes", [codes[key(row)] for row in a]
    yield "indices", list(groups.values())
    yield "sizes", [len(ids) for ids in groups.values()]
    yield "counts", [len(xs) for xs in samples]
    yield "means", [statistics.fmean(xs) if xs else -999.0 for xs in samples]
    yield "deviations", [statistics.stdev(xs) if len(xs) > 1 else -999.0 for xs in samples]
    yield "first", [ids[0] for ids in groups.values()]
    ordered = list(range(len(a)))
    for pos in reversed(range(len(js))):
        col = js[pos] - 1
        live = [i for i in ordered if a[i][col] is not None]
        missing = [i for i in ordered if a[i][col] is None]
        ordered = sorted(live, key=lambda i: a[i][col], reverse=pos == 1) + missing
    yield "order", ordered

    # Deliberately scan all pairs, independently of the encoded Yulang keys.
    hits = [
        [j for j, other in enumerate(b) if None not in key(row) and key(row) == key(other)]
        for row in a
    ]
    inner = [(i, j) for i, ids in enumerate(hits) for j in ids]
    left = [(i, j) for i, ids in enumerate(hits) for j in (ids or [-1])]
    matched = {j for _, j in inner}
    full = left + [(-1, j) for j in range(len(b)) if j not in matched]
    for name, pairs in [("inner", inner), ("left", left), ("full", full)]:
        yield f"{name} left IDs", [i for i, _ in pairs]
        yield f"{name} right IDs", [j for _, j in pairs]
    for col, pad in enumerate([-1111, -1111.0, "∅", False]):
        xs = [a[i][col] if i >= 0 else b[j][col] if col + 1 in js else None for i, j in full]
        if col >= 2:
            yield f"full mask {col}", [x is not None for x in xs]
        filled = [pad if x is None else x for x in xs]
        yield f"full values {col}", ("[" + ", ".join(filled) + "]" if col == 2 else filled)
    yield "semi", [i for i, ids in enumerate(hits) if ids]
    yield "anti", [i for i, ids in enumerate(hits) if not ids]


def verify(binary, write_yu=None):
    a, b, values = tables()
    program = source(a, b, values)
    if write_yu is not None:
        write_yu.mkdir(parents=True, exist_ok=True)
        (write_yu / "dataframe_keys.yu").write_text(program, encoding="utf-8")
    result = subprocess.run(
        [binary, "run"], input=program, text=True, capture_output=True, timeout=120, check=False
    )
    if result.returncode:
        raise RuntimeError(result.stderr)
    cases = [(js, label, x) for js in KEYS for label, x in reference(a, b, values, js)]
    for line, (js, label, expected) in zip(result.stdout.splitlines(), cases, strict=True):
        actual = line if isinstance(expected, str) else json.loads(line)
        if label in ("means", "deviations"):
            ok = all(
                math.isclose(x, y, rel_tol=2e-12, abs_tol=2e-12)
                for x, y in zip(actual, expected, strict=True)
            )
        else:
            ok = actual == expected
        if not ok:
            raise AssertionError(f"keys {js}: {label}\nexpected {expected}\ngot {actual}")
    return len(cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    print(f"{verify(args.binary.resolve(), args.write_yu)} typed table comparisons passed")
