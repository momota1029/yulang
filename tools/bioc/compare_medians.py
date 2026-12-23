#!/usr/bin/env python3
"""Compare permutations, interpolation and discrete cuts with R and matrixStats."""

import argparse
from itertools import product
from pathlib import Path
import random
import subprocess

from compare import literal, run

TIES = ("min", "max", "mean", "weighted")

REFERENCE = r"""
suppressPackageStartupMessages(library(matrixStats))
data <- jsonlite::fromJSON(file("stdin"), simplifyVector=FALSE)
for (pair in data) {
    x <- as.double(unlist(pair[[1L]]))
    w <- as.double(unlist(pair[[2L]]))
    # Check the order itself, even when the changed edges are far
    # from the median. Filtering zero weights belongs to the reducers.
    ids <- sort.int(x, method="quick", index.return=TRUE)$ix
    med <- weightedMedian(x, w)
    mad <- weightedMad(x, w, constant=1)
    cuts <- vapply(c("min","max","mean","weighted"),
                   function(t) weightedMedian(x, w, ties=t), numeric(1))
    cat(sprintf("%.17g", c(med, mad, cuts)), ids - 1L, "\n")
}
"""


def samples():
    yield [3, 0, 1, -4, 0, -2], [1, 3, 4, 5, 6, 7]
    yield [0, 0, 10], [1, 2, 5]
    yield [2, -3, -2, 1, 0], [1, 2, 3, 4, 1]
    # A rounded complement can equal 1/2 even when the prefix is smaller.
    for gap in (0.0, 2**-54, 2**-53, 2**-52):
        yield [-1.0, 1.0], [0.5 - gap, 0.5]
    yield [9, -2, 1, 4, 5], [1, 1, 0, 0, 0]
    yield [1, 4, 10, 16], [1, 2, 3, 0]
    rng = random.Random(2298)

    def weights(n):
        w = [rng.randrange(24) / 8 for _ in range(n)]
        w[rng.randrange(n)] = 1.0
        return w

    for n in range(1, 8):
        for x in product((-1, 0, 1), repeat=n):
            yield x, weights(n)
    # Include short intervals around the insertion threshold, long
    # partitions, ties spanning the pivot and both input directions.
    for n in [*range(8, 33), 63, 64, 65, 127, 128, 129, 257, 511, 1025, 2049]:
        for k in (1, 3, n):
            x = [rng.randrange(-k, k + 1) for _ in range(n)]
            for values in (x, sorted(x), sorted(x, reverse=True)):
                yield values, weights(n)

    # Non-dyadic fractions also test the order of the input sum,
    # normalization, and final rounding before taking deviations.
    rng = random.Random(61223)
    for n in [*range(3, 14), 22, 35, 63, 102]:
        for i in range(25):
            pool = [rng.randint(-100, 100) / 10.0 for _ in range(1 + n // 4)]
            if i % 3 == 0:
                pool[0] = 0
            x = [rng.choice(pool) for _ in range(n)]
            w = [rng.randrange(101) / 100 for _ in range(n)]
            if i % 2 == 0:
                for j in range(0, n, 4):
                    w[j] = 0.0
            w[n // 2] = 0.3
            yield x, w


def batches(cases):
    start = size = 0
    for i, (xs, _) in enumerate(cases):
        if size + len(xs) > 2400 or i - start >= 180:
            yield start, i
            start = i
            size = 0
        size += len(xs)
    yield start, len(cases)


def check_axes(args, seed, n, p):
    """Keep implicit zeros, missing positions and zero weights independent."""
    rng = random.Random(seed)
    pool = [-3.1, -1.2, 0.0, 0.0, 0.0, 0.0, 1.3, 2.1, 4.0]
    data = [[rng.choice(pool) for _ in range(p)] for _ in range(n)]
    mask = [[rng.random() >= 0.2 for _ in row] for row in data]

    def weights(k):
        return [rng.randint(1, 69) / 10 if i % 4 else 0.0 for i in range(k)]

    rw, cw = weights(p), weights(n)
    query = literal(dict(data=data, mask=mask, rw=rw, cw=cw))
    script = r"""
    library(matrixStats)
    a <- jsonlite::fromJSON(file("stdin"))
    emit <- function(v) cat(sprintf("%.17g", v), "\n")
    for (z in list(a$data, replace(a$data, !a$mask, NA_real_))) {
        emit(rowWeightedMedians(z, w=a$rw, na.rm=TRUE))
        emit(rowWeightedMads(z, w=a$rw, na.rm=TRUE))
        for (t in c("min","max","mean","weighted"))
            emit(rowWeightedMedians(z, w=a$rw, na.rm=TRUE, ties=t))
        emit(colWeightedMedians(z, w=a$cw, na.rm=TRUE))
        emit(colWeightedMads(z, w=a$cw, na.rm=TRUE))
        for (t in c("min","max","mean","weighted"))
            emit(colWeightedMedians(z, w=a$cw, na.rm=TRUE, ties=t))
    }
    """
    ref = subprocess.check_output(
        [args.rscript, "--vanilla", "-e", script], input=query, text=True, timeout=120
    )
    expected = [list(map(float, line.split())) for line in ref.splitlines()]
    setup = f"""use std::bioc::*
use std::bioc::matrix::*
use std::bioc::delayed::*
use std::bioc::missing::*
use std::bioc::sparse::*
use std::stats::weights::*
my a = assay_array {literal(data)}
my mask = {literal(mask)}
my d = delayed_array a
my m = sparsify_array a
my rw = {literal(rw)}
my cw = {literal(cw)}
"""
    calls = []
    for x in ("a", "d", "m"):
        setup += f"my {x}m = {x}.with_presence mask\n"
        for source, kind in [(x, ""), (x + "m", "observed_")]:
            for axis, weight in (("row", "rw"), ("col", "cw")):
                for op in ("medians", "mads"):
                    calls.append(f"{source}.{axis}_{kind}weighted_{op}_r {weight}")
                for t in TIES:
                    calls.append(f"{source}.{axis}_{kind}weighted_medians_with tie_{t} {weight}")
    program = setup + "".join(f"say: {call}\n" for call in calls)
    got = run(args, f"axis_{n}_{p}", program)
    for call, actual, want in zip(calls, got, expected * 3, strict=True):
        if actual != want:
            raise AssertionError(f"{n}x{p} {call}: {actual} vs {want}")
    return sum(map(len, got))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    cases = list(samples())
    ref = subprocess.check_output(
        [args.rscript, "--vanilla", "-e", REFERENCE], input=literal(cases), text=True, timeout=180
    ).splitlines()
    if len(ref) != len(cases):
        raise AssertionError("reference length")
    cuts = ",".join(f"weighted_median_with tie_{t} w x" for t in TIES)
    for start, stop in batches(cases):
        data = ",".join(f"({literal(x)},{literal(w)})" for x, w in cases[start:stop])
        program = f"""use std::stats::order::{{*,r_quick_order}}
use std::stats::weights::*
for (x,w) in [{data}]:
    say: r_quick_order x
    say [weighted_median_r w x,weighted_mad_r w x,{cuts}]
"""
        out = iter(run(args, f"medians_{start:04}", program))
        for i, (order, results, line) in enumerate(
            zip(out, out, ref[start:stop], strict=True), start
        ):
            fields = line.split()
            split = 2 + len(TIES)
            expected = list(map(float, fields[:split]))
            ids = fields[split:]
            if order != list(map(int, ids)):
                raise AssertionError(f"case {i}: order differs")
            if results != expected:
                raise AssertionError(f"case {i}: {results} vs {expected}")
    print(f"{len(cases)} permutations ({sum(len(x) for x, _ in cases)} indices) matched R")
    print(f"{(2 + len(TIES)) * len(cases)} medians and raw MADs matched matrixStats")
    shapes = [(13, 17), (29, 23), (33, 51), (62, 17)]
    count = sum(check_axes(args, 312905 + i, n, p) for i, (n, p) in enumerate(shapes))
    print(f"{count} row/column medians and scaled MADs matched matrixStats")


if __name__ == "__main__":
    main()
