"""Arithmetic only. Verify against independent decimal outputs outside the timer."""
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(30000)
root = Path(sys.argv[1])


def loop(n):
    x = 7
    for i in range(n):
        x = 3*x+i
    return x


def block(n):
    p, s, d, length = 3, 0, 1, 1
    for bit in bin(n)[3:]:
        p, s, d, length = p*p, s+d*length+p*s, d+p*d, length*2
        if bit == "1":
            p, s, d, length = 3*p, length+3*s, 1+3*d, length+1
    return s+p*7


print("rows", "mode", "answer", "median_ns", *range(9), sep="\t")
for n in (4096, 16384):
    expected = int((root / f"digits_plain{n}.out").read_text())
    for run in (loop, block):
        runs = []
        for _ in range(13):
            start = perf_counter_ns()
            value = run(n)
            answer = value % 1000003
            runs.append(perf_counter_ns()-start)
            assert value == expected
        print(n, run.__name__, answer, median(runs[4:]), *runs[4:], sep="\t")
