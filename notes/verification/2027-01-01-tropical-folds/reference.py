"""Arithmetic only. Verify against independent decimal outputs outside the timer."""
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(30000)
root = Path(sys.argv[1])


def loop(n):
    a, b = 0, 5
    for _ in range(n):
        a, b = min(a+3, b+1), min(a+2, b+4)
    return a+97*b


def block(n):
    a, b = 0, 5
    p, q, r, s = 3, 1, 2, 4
    while n:
        if n % 2:
            a, b = min(p+a, q+b), min(r+a, s+b)
        n //= 2
        if n:
            p, q, r, s = (min(p+p, q+r), min(p+q, q+s),
                          min(r+p, s+r), min(r+q, s+s))
    return a+97*b


print("rows", "mode", "answer", "median_ns", *range(9), sep="\t")
for n in (4096, 65536):
    expected = int((root / f"paths{n}.out").read_text())
    for run in (loop, block):
        runs = []
        for _ in range(13):
            start = perf_counter_ns()
            value = run(n)
            answer = value
            runs.append(perf_counter_ns()-start)
            assert value == expected
        print(n, run.__name__, answer, median(runs[4:]), *runs[4:], sep="\t")
