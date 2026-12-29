"""Test gap methods against functions, exact Python results and optionally pandas and R."""

import argparse
import csv
import io
import json
import math
import random
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from check_dataframe import run

# The low six bits of a group's id give its observation mask, in order.
# Interleave the groups. Mask id 19 itself to exercise an incomplete key.
WIDTH = 6
GROUPS = 2**WIDTH
N = WIDTH * GROUPS
CASES = ("whole", "by id", "after split")
FIELDS = "prior later prior2 later2 since until gap even timed scaled".split()

SOURCE = r"""use std::stats::dataframe::*
use std::stats::frame_groups::*

my n = 64
my bits = [1,2,4,8,16,32]
my row = [..(0..<(6*n))]
my key i = builtin::int_mod(i,n)
my step i = builtin::int_div(i,n)
my seen i = builtin::int_mod(builtin::int_div(key(i),bits[step(i)]),2) == 1
my tick i = step(i)*step(i)*n+key(i)
my sample i = builtin::int_mod(i*13,37)-18
my d = dataframe [
    masked_int_column "id" (row.map key) (row.map: \i -> not (key i == 19)),
    masked_int_column "value" (row.map sample) (row.map seen),
    int_column "time" (row.map: \i -> 1152921504606846976+tick(i)),
    float_column "axis" (row.map: \i -> tick(i)*0.5),
    int_column "whole" (row.map: \_ -> 0)]
my x = d.ints 1
my y = map_float x: \v -> v*0.25
my show (g:frame_groups) =
    my out = dataframe [
        (g.carry_forward x).as_column "prior",
        (g.carry_backward x).as_column "later",
        (g.carry_forward_limit 2 x).as_column "prior2",
        (g.carry_backward_limit 2 x).as_column "later2",
        (g.rows_since_present x).as_column "since",
        (g.rows_until_present x).as_column "until",
        (g.gap_size x).as_column "gap",
        (g.interpolate_rows x).as_column "even",
        (g.interpolate_at (d.ints 2) x).as_column "timed",
        (g.interpolate_at (d.floats 3) y).as_column "scaled"]
    print: out.format_delimited ","
my g = d.grouped [0]
show: d.grouped [4]
show g
show: g.split_before: row.map: \i -> step i == 3
"""


def data():
    # The time field omits the common 2**60 before pandas and R convert
    # coordinates to floats. All the interpolation weights stay the same.
    for i in range(N):
        step, key = divmod(i, GROUPS)
        yield (
            None if key == 19 else key,
            step // 3,
            GROUPS * step**2 + key,
            i * 13 % 37 - 18 if key & (1 << step) else None,
        )


def exact_rows():
    # Search left and right independently at each position. Using the
    # original observations also keeps limited fills from starting afresh.
    rows = list(data())
    for depth in range(len(CASES)):
        groups = defaultdict(list)
        for i, row in enumerate(rows):
            groups[row[:depth]].append(i)
        output = [None] * N
        for members in groups.values():
            def value(p):
                return rows[members[p]][3]

            def tick(p):
                return rows[members[p]][2]

            seen = [p for p in range(len(members)) if value(p) is not None]
            for p, i in enumerate(members):
                a = max((j for j in seen if j <= p), default=-1)
                b = min((j for j in seen if j >= p), default=len(members))
                since = p - a if a >= 0 else None
                until = b - p if b < len(members) else None
                prior = value(a) if since is not None else None
                later = value(b) if until is not None else None
                prior2 = prior if since is not None and since <= 2 else None
                later2 = later if until is not None and until <= 2 else None
                gap = 0 if value(p) is not None else b - a - 1
                if prior is None or later is None:
                    even = timed = scaled = None
                elif a == b:
                    even = timed = float(prior)
                    scaled = timed / 4
                else:
                    even = float(prior + Fraction(p - a, b - a) * (later - prior))
                    weight = Fraction(tick(p) - tick(a), tick(b) - tick(a))
                    result = prior + weight * (later - prior)
                    timed, scaled = float(result), float(result / 4)
                output[i] = (prior, later, prior2, later2, since, until, gap, even, timed, scaled)
        yield from output


def pandas_rows():
    import pandas as pd

    d = pd.DataFrame(data(), columns=["id", "part", "time", "value"])
    d["whole"] = 0
    for keys in [["whole"], ["id"], ["id", "part"]]:
        tables = []
        for _, part in d.groupby(keys, dropna=False, sort=False):
            x = part.value
            rank = pd.Series(range(len(x)), index=x.index)
            measured = rank.where(x.notna())
            run = x.notna().cumsum()
            gap = x.isna().groupby(run).transform("sum").where(x.isna(), 0)
            timed = pd.Series(x.to_numpy(), index=part.time).interpolate(
                method="index", limit_area="inside"
            )
            scaled = pd.Series(x.to_numpy() / 4, index=part.time / 2).interpolate(
                method="index", limit_area="inside"
            )
            tables.append(
                pd.DataFrame(
                    {
                        "prior": x.ffill(),
                        "later": x.bfill(),
                        "prior2": x.ffill(limit=2),
                        "later2": x.bfill(limit=2),
                        "since": rank - measured.ffill(),
                        "until": measured.bfill() - rank,
                        "gap": gap,
                        "even": x.interpolate(limit_area="inside"),
                        "timed": timed.to_numpy(),
                        "scaled": scaled.to_numpy(),
                    }
                )
            )
        for row in pd.concat(tables).sort_index().itertuples(index=False, name=None):
            yield tuple(None if pd.isna(v) else v for v in row)


def r_rows():
    # The first group has no observations. fifelse preserves NA_integer_
    # even there, so this group cannot make later results logical.
    code = """options(warn=2)
library(data.table)
setDTthreads(1L)
d <- as.data.table(read.csv(file("stdin"), na.strings=""))
d[, whole := 0L]
bridge <- function(t, x) {
    if (sum(!is.na(x)) < 2L) return(as.double(x))
    approx(t, x, xout=t, rule=1L)$y
}
for (keys in list("whole", "id", c("id", "part"))) {
    z <- copy(d)
    z[, c("prior","later","prior2","later2","since","until","gap","even","timed","scaled") := {
        x <- value
        pos <- seq_len(.N)
        seen <- ifelse(is.na(x), NA_integer_, pos)
        since <- pos - nafill(seen, "locf")
        until <- nafill(seen, "nocb") - pos
        a <- nafill(x, "locf")
        b <- nafill(x, "nocb")
        widths <- rle(is.na(x))
        gap <- rep(widths$lengths * widths$values, widths$lengths)
        list(a,b,fifelse(since <= 2L,a,NA_integer_),fifelse(until <= 2L,b,NA_integer_),
             since,until,gap,bridge(pos,x),bridge(time,x),bridge(time/2,x/4))
    }, by=keys]
    write.csv(z[, .(prior,later,prior2,later2,since,until,gap,even,timed,scaled)],
              na="", row.names=FALSE)
}"""
    buf = io.StringIO()
    writer = csv.writer(buf)
    writer.writerow(["id", "part", "time", "value"])
    writer.writerows(data())
    text = subprocess.check_output(
        ["Rscript", "--vanilla", "-e", code], input=buf.getvalue(), text=True, timeout=90
    )
    return parse_rows(text)


def parse_rows(text):
    rows = csv.reader(io.StringIO(text), strict=True)
    for label in CASES:
        if next(rows) != FIELDS:
            raise AssertionError(f"{label}: unexpected columns")
        for _ in range(N):
            row = next(rows)
            if len(row) != len(FIELDS):
                raise AssertionError(f"{label}: wrong field count {row}")
            yield tuple(None if not v else (int(v) if j < 7 else float(v)) for j, v in enumerate(row))
    if next(rows, None) is not None:
        raise AssertionError("unexpected trailing output")


def compare(actual, reference, name, exact=False):
    for i, (row, expected) in enumerate(zip(actual, reference, strict=True)):
        for j, (got, want) in enumerate(zip(row, expected, strict=True)):
            if got is not None and want is not None and j >= 7:
                ok = got.hex() == want.hex() if exact else math.isclose(
                    got, want, abs_tol=1e-13, rel_tol=1e-13
                )
            else:
                ok = got == want
            if not ok:
                case = CASES[i // N]
                raise AssertionError(
                    f"{name}, {case}, row {i % N}, {FIELDS[j]}: expected {want}, got {got}"
                )
    print(f"{name}: {len(actual)} rows across {len(CASES)} groupings passed")


def wide_cases():
    tiny = math.ulp(0.0)
    high, low = sys.float_info.max, sys.float_info.min
    # (left, at, right, value_left, value_right). Include opposite signs,
    # a one-ulp interval, underflow in either direction and halfway ties.
    cases = [
        (-high, -0.0, high, -high, high),
        (-high, tiny, high, -high, high),
        (-high, -tiny, high, -high, high),
        (-tiny, 0.0, tiny, 0.0, tiny),
        (-tiny, 0.0, tiny, 0.0, 3 * tiny),
        (-tiny, -0.0, tiny, 0.0, -tiny),
        (-high, 0.0, low, high, -high),
        (-high, -low, low, -high, high),
        (0.0, 1.0, high, -0.0, -0.0),
        (1.0, math.nextafter(1.0, 2.0), 2.0, 1.0, -1.0),
        (-1.0, 0.0, high, high, high),
        (1.0, 2.0, 3.0, -low, low),
        (low - 2 * tiny, low - tiny, low, low, low - tiny),
        (0.0, 1.0, 1.0 + 2**-52, -0.0, tiny),
        (-high, math.nextafter(high, 0.0), high, -high, -0.0),
        (1.0, 2.0, 3.0, high, math.nextafter(high, 0.0)),
    ]
    rng = random.Random(20261226)

    def sample():
        value = math.ldexp(1.0 + rng.random(), rng.randint(-1074, 1023))
        return rng.choice([-value, value])

    while len(cases) < 128:
        a, t, b = sorted(sample() for _ in range(3))
        if a < t < b:
            cases.append((a, t, b, sample(), sample()))
    return cases


def verify_wide(binary, write_yu):
    cases = wide_cases()
    data = ["id,time,x"]
    expected = []
    for p in range(3):
        for i, (a, t, b, u, v) in enumerate(cases):
            time = (a, t, b)[p]
            if p == 1:
                data.append(f"{i},{time},")
                left, at, right, x, y = map(Fraction, (a, t, b, u, v))
                estimate = x + (at - left) * (y - x) / (right - left)
                expected.append((float((x + y) / 2), float(estimate)))
            else:
                z = u if p == 0 else v
                data.append(f"{i},{time},{z}")
                expected.append((z, z))
    raw = json.dumps("\n".join(data))
    source = f"""use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = delimited_frame "," [int_type,float_type,float_type] {raw}
my g = d.grouped [0]
my x = d.floats 2
my r = g.interpolate_rows x
my u = g.interpolate_at (d.floats 1) x
my result = dataframe [r.as_column "even",u.as_column "timed"]
print: result.format_delimited ","
"""
    text = run(binary, source, write_yu, "dataframe_gaps_binary64.yu")
    rows = csv.reader(io.StringIO(text), strict=True)
    names = ["even", "timed"]
    if next(rows) != names:
        raise AssertionError("unexpected binary64 columns")
    for i, (row, want) in enumerate(zip(rows, expected, strict=True)):
        for name, got, value in zip(names, row, want, strict=True):
            if float(got).hex() != value.hex():
                raise AssertionError(f"binary64 row {i}, {name}: expected {value}, got {got}")
    print(f"Python Fraction: {len(expected)} binary64 rows passed")


def verify_methods(binary, write_yu):
    # Import the methods for the older {values,present} columns too.
    # A new series method must resolve to the typed operation in this scope.
    inputs = [
        ("int", "ints", "[1,0,9,7,8,3,4,0]"),
        ("float", "floats", "[0.25,0.0,9.5,7.0,8.0,3.0,4.0,0.0]"),
        ("bool", "bools", "[false,true,true,true,false,true,false,true]"),
        ("str", "strings", '["","a","b","c","d","e","f","NA"]'),
    ]
    shared = [
        "carry_forward",
        "carry_backward",
        "carry_forward_limit 1",
        "carry_backward_limit 1",
        "rows_since_present", "rows_until_present", "gap_size",
    ]
    numeric = ["interpolate_rows", "interpolate_at (d.ints 2)", "interpolate_at (d.floats 3)"]
    count = 0
    for kind, project, values in inputs:
        head = f"""use std::stats::dataframe::*
use std::stats::frame_groups::*
use std::stats::missing::*
use std::stats::methods::*
my d = dataframe [
    int_column "id" [1,2,1,2,1,2,1,2],
    masked_{kind}_column "x" {values} [true,false,false,true,false,false,true,true],
    int_column "t" [0,1,3,5,7,8,11,13],
    float_column "u" [0.0,1.0,1.5,2.0,2.5,4.0,4.5,9.0]]
my x = d.{project} 1
my g = d.grouped [0]
"""
        checks = []
        operations = shared + numeric if kind in ("int", "float") else shared
        for call in operations:
            name, _, args = call.partition(" ")
            within = f"{name}_within {args} x g" if args else f"{name}_within x g"
            checks.append(f"say: (x.{call}).options == ({call} x).options")
            checks.append(f"say: (g.{call} x).options == ({within}).options")
        source = head + "\n".join(checks) + "\n"
        text = run(binary, source, write_yu, f"dataframe_gaps_{kind}.yu")
        for expr, actual in zip(checks, text.splitlines(), strict=True):
            if actual != "true":
                raise AssertionError(f"{kind}: {expr} gave {actual}")
        count += len(checks)
    print(f"{count} typed series and group calls matched their functions")


def verify(binary, write_yu=None, external=False):
    actual = list(parse_rows(run(binary, SOURCE, write_yu, "dataframe_gaps.yu")))
    compare(actual, exact_rows(), "Python", exact=True)
    verify_wide(binary, write_yu)
    verify_methods(binary, write_yu)
    if external:
        compare(actual, pandas_rows(), "pandas")
        compare(actual, r_rows(), "R data.table and approx")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--write-yu", type=Path)
    parser.add_argument("--external", action="store_true", help="also check pandas and R")
    args = parser.parse_args()
    verify(args.binary.resolve(), args.write_yu, args.external)
