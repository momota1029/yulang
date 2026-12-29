"""Compare typed columns with an independent, row-by-row Python reference."""

import argparse
import csv
import io
import itertools
import json
import math
import random
import statistics
import subprocess
from pathlib import Path

# Columns 1..4 in left correspond to 4..1 in right. Both start with a row ID.
KEYS = [[1], [2], [3], [4], [1, 3], [4, 2, 3], [3, 1, 2, 4]]
DISTANCES = [0, 1, 2, 7, 40]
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
        + f"my distances = {DISTANCES}\n"
    )
    return setup + r"""
my id = a.ints 1
my x = a.floats 2
my flag = a.bools 4
my reading = a.floats 5
my step = map_int flag: \b -> if b: 1 else: 0
my index = zip_int id step: \v i -> v+i
my title = map_str index: \k -> "%{k}"
my label = zip_str title (a.strings 3): \s name -> s+"/"+name
my negative = map_bool id: \v -> v < 0
my active = zip_bool negative flag: \neg yes -> neg or yes
my scale = map_float step: \k -> k+0.5
my adjusted = zip_float reading scale: \v r -> v*r
my fallback = coalesce x reading
my selected = if_else active adjusted fallback
say: index.present
say: index.filled 0
say: label.present
say: label.filled "∅"
say: active.present
say: active.filled false
say: adjusted.present
say: adjusted.filled 0.0
say: fallback.present
say: fallback.filled 0.0
say: selected.present
say: selected.filled 0.0
my position = a.ints 0
my text = a.strings 3
my show_runs(g: frame_groups) =
    say: g.codes
    say: g.first
    say: g.sizes
    say: g.row_index.required
    say: g.reverse_index.required
    say: g.group_size.required
    say: ((g.first_rows 2).ints 0).required
    say: ((g.last_rows 2).ints 0).required
    say: (g.running_count text).required
    my total = g.running_sum id
    say: total.present
    say: total.filled 0
    say: (g.running_min id).filled 0
    say: (g.running_max id).filled 0
    say: (g.running_mean reading).filled 0.0
    say: (g.scan_present id 7: \s x -> s*2+x).filled 0
my show_offsets prior later delta movement different =
    say: (prior.ints 0).filled (-1)
    say: later.filled (-1)
    say: delta.present
    say: delta.filled 0
    say: movement.present
    say: movement.filled 0.0
    say: different.present
    say: different.filled false
for distance in distances:
    my prior = a.lag distance
    my later = position.lead distance
    my delta = id.row_diff distance
    my movement = x.row_diff distance
    show_offsets prior later delta movement: text.changed distance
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
    show_runs: a.runs js
    show_runs: g.split_before: flag.filled false
    for distance in distances:
        my prior = g.lag distance a
        my later = g.lead distance position
        my delta = g.row_diff distance id
        my movement = g.row_diff distance x
        show_offsets prior later delta movement: g.changed distance text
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


def derived(rows, values):
    # Compute each row independently. In particular an absent flag is
    # different from False, and a measured zero wins over the fallback.
    columns = {k: [] for k in ("index", "label", "active", "adjusted", "fallback", "selected")}
    for (key, x, name, flag), y in zip(rows, values, strict=True):
        live = key is not None and flag is not None
        index = key + int(flag) if live else None
        label = f"{index}/{name}" if live and name is not None else None
        active = (key < 0 or flag) if live else None
        adjusted = y * (1.5 if flag else 0.5) if y is not None and flag is not None else None
        fallback = x if x is not None else y
        selected = None if active is None else (adjusted if active else fallback)
        for col, cell in zip(
            columns.values(), [index, label, active, adjusted, fallback, selected], strict=True
        ):
            col.append(cell)
    for name, xs in columns.items():
        yield f"{name} mask", [x is not None for x in xs]
        pad = {"index": 0, "label": "∅", "active": False}.get(name, 0.0)
        filled = [pad if x is None else x for x in xs]
        yield name, ("[" + ", ".join(filled) + "]" if name == "label" else filled)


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
    runs = [list(block) for _, block in itertools.groupby(range(len(a)), lambda i: key(a[i]))]
    yield from run_stats("adjacent", a, values, runs)
    # Split each parent independently, then restore global encounter order.
    parts = []
    for ids in groups.values():
        breaks = [p for p, i in enumerate(ids) if p == 0 or a[i][3]]
        parts.extend(ids[lo:hi] for lo, hi in itertools.pairwise(breaks + [len(ids)]))
    yield from run_stats("split", a, values, sorted(parts, key=lambda part: part[0]))
    yield from offsets(a, [groups[key(row)] for row in a])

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


def run_stats(label, rows, values, groups):
    # Deliberately recalculate each prefix from its slice, independently of
    # the incremental state and source-order scatter in the implementation.
    codes = {i: k for k, ids in enumerate(groups) for i in ids}
    members = [groups[codes[i]] for i in range(len(rows))]
    ranks = [ids.index(i) for i, ids in enumerate(members)]
    reverse = [len(ids) - 1 - p for ids, p in zip(members, ranks, strict=True)]
    yield f"{label} codes", [codes[i] for i in range(len(rows))]
    yield f"{label} first", [ids[0] for ids in groups]
    yield f"{label} sizes", list(map(len, groups))
    yield f"{label} positions", ranks
    yield f"{label} reverse", reverse
    yield f"{label} size at row", list(map(len, members))
    yield f"{label} first two", [i for i, p in enumerate(ranks) if p < 2]
    yield f"{label} last two", [i for i, p in enumerate(reverse) if p < 2]
    before = [ids[: p + 1] for ids, p in zip(members, ranks, strict=True)]
    yield f"{label} counts", [sum(rows[j][2] is not None for j in ids) for ids in before]
    ints = [[rows[j][0] for j in ids if rows[j][0] is not None] for ids in before]
    reading = [[values[j] for j in ids if values[j] is not None] for ids in before]
    yield f"{label} observed", [row[0] is not None for row in rows]
    for fn in (sum, min, max):
        yield f"{label} {fn.__name__}", [
            fn(xs) if rows[i][0] is not None else 0 for i, xs in enumerate(ints)
        ]
    yield f"{label} mean", [
        statistics.fmean(xs) if values[i] is not None else 0.0 for i, xs in enumerate(reading)
    ]
    yield f"{label} custom", [
        sum(v << j for j, v in enumerate(reversed([7, *xs]))) if rows[i][0] is not None else 0
        for i, xs in enumerate(ints)
    ]


def offsets(rows, members):
    # Look up each destination's local rank independently. Missing payloads
    # contribute to the rank just like present ones.
    ranks = [ids.index(i) for i, ids in enumerate(members)]

    def lookup(i, shift):
        p = ranks[i] + shift
        return members[i][p] if 0 <= p < len(members[i]) else -1

    for k in DISTANCES:
        earlier = [lookup(i, -k) for i in range(len(rows))]
        yield f"offset {k} lag", earlier
        yield f"offset {k} lead", [lookup(i, k) for i in range(len(rows))]
        for j, name, pad in [(0, "int", 0), (1, "float", 0.0), (2, "changed", False)]:
            cells = []
            for row, previous in zip(rows, earlier, strict=True):
                x = row[j]
                y = rows[previous][j] if previous != -1 else None
                if x is None or y is None:
                    cells.append(None)
                else:
                    cells.append(x != y if name == "changed" else x - y)
            yield f"offset {k} {name} mask", [v is not None for v in cells]
            yield f"offset {k} {name}", [pad if v is None else v for v in cells]


def run(binary, program, write_yu, name):
    if write_yu is not None:
        write_yu.mkdir(parents=True, exist_ok=True)
        (write_yu / name).write_text(program, encoding="utf-8")
    # Preserve CRLF within quoted cells, including on the return trip.
    result = subprocess.run(
        [binary, "run"], input=program.encode(), capture_output=True, timeout=120, check=False
    )
    if result.returncode:
        raise RuntimeError(result.stderr.decode())
    return result.stdout.decode()


def verify_pivots(binary, write_yu):
    ids = ["flag", "id", "location"]
    names = ['rate,"base"', "threshold\t2", "遅\n延"]
    data = [
        (True, 2**53, "川,海", -0.0, 0.5, None),
        (True, 2**53 + 1, "川,海", 0.0, -3.25, 1e-322),
        (False, None, ' x"y\r\nz ', 5e-324, math.pi, 1e308),
        (None, None, ' x"y\r\nz ', -5e-324, -math.pi, -1e308),
        (True, -1, None, None, None, None),
        (False, -(2**70), "%{data}", 1.0000000000000002, -2.2250738585072014e-308, 1.25),
    ]
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, quoting=csv.QUOTE_ALL)
    writer.writerow([ids[1], ids[2], ids[0], *names])
    for flag, number, text, *xs in data:
        writer.writerow([number, text, None if flag is None else int(flag), *xs])
    # Inject data as bytes, never as Yulang source or a string template.
    payload = list(stream.getvalue().encode("utf-8-sig"))
    program = f"""use std::stats::dataframe::*
use std::stats::frame_reshape::*
my csv = builtin::bytes_to_utf8_lossy {payload}
my d = delimited_frame "," [int_type,str_type,bool_type,float_type,float_type,float_type] csv
my long = d.longer [2,0,1] "measure" "value"
my wide = long.wider [0,1,2] 3 4
say: long.format_delimited "\\t"
say: wide.format_delimited "\\t"
"""
    output = run(binary, program, write_yu, "dataframe_pivots.yu")
    records = csv.reader(io.StringIO(output, newline=""), delimiter="\t", strict=True)
    expected = [ids + ["measure", "value"]]
    for row in data:
        for name, x in zip(names, row[3:], strict=True):
            expected.append([*row[:3], name, x])
    # Both format_delimited and say end in a newline.
    expected.extend([[], ids + names, *data, []])
    for i, (row, wanted) in enumerate(zip(records, expected, strict=True)):
        for actual, value in zip(row, wanted, strict=True):
            if isinstance(value, float):
                # Exact binary64 comparison, including the sign of zero.
                correct = float(actual).hex() == value.hex()
            elif isinstance(value, bool):
                correct = actual == str(value).lower()
            else:
                correct = actual == ("" if value is None else str(value))
            if not correct:
                raise AssertionError(f"pivot record {i}: expected {value!r}, got {actual!r}")
    return sum(bool(row) for row in expected)


def exact(x, y):
    # Equality alone would accept True as 1 and lose the sign of zero.
    if type(x) is not type(y):
        return False
    if isinstance(y, list):
        return len(x) == len(y) and all(exact(a, b) for a, b in zip(x, y, strict=True))
    return x.hex() == y.hex() if isinstance(y, float) else x == y


def verify(binary, write_yu=None):
    a, b, values = tables()
    output = run(binary, source(a, b, values), write_yu, "dataframe_keys.yu")
    cases = [("derived", label, x) for label, x in derived(a, values)]
    cases.extend(("all", label, x) for label, x in offsets(a, [range(len(a))] * len(a)))
    cases.extend((js, label, x) for js in KEYS for label, x in reference(a, b, values, js))
    for line, (js, label, expected) in zip(output.splitlines(), cases, strict=True):
        actual = line if isinstance(expected, str) else json.loads(line)
        if label in ("means", "deviations"):
            ok = all(
                math.isclose(x, y, rel_tol=2e-12, abs_tol=2e-12)
                for x, y in zip(actual, expected, strict=True)
            )
        else:
            ok = exact(actual, expected)
        if not ok:
            raise AssertionError(f"keys {js}: {label}\nexpected {expected}\ngot {actual}")
    return len(cases) + verify_pivots(binary, write_yu)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    print(f"{verify(args.binary.resolve(), args.write_yu)} typed table comparisons passed")
