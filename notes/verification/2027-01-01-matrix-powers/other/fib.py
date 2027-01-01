"""Time individual F(n) evaluations and check every bit outside the timer."""
import argparse
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import perf_counter_ns


def oracle(n):
    # Coefficient of x in x**n modulo x² - x - 1. Multiply pairs a*x + b.
    def mul(a, b, c, d):
        return a*c + a*d + b*c, a*c + b*d

    acc, base = (0, 1), (1, 0)
    while n:
        if n & 1:
            acc = mul(*acc, *base)
        n >>= 1
        if n:
            base = mul(*base, *base)
    return acc[0]


def loop(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def doubling(n):
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c, d = a * (2*b - a), a*a + b*b
        a, b = (c, d) if bit == "0" else (d, c + d)
    return a


parser = argparse.ArgumentParser()
mode = parser.add_mutually_exclusive_group(required=True)
mode.add_argument("--oracle", type=Path, help="write F(1000000) in decimal and exit")
mode.add_argument("--samples", type=Path, help="write raw times, summary on stdout")
args = parser.parse_args()
if args.oracle:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args.oracle.write_text(str(oracle(1_000_000)) + "\n")
    sys.exit()

warm, runs = 3, 9
small = (1024, 4096, 16384)
sizes = (*small, 1_000_000)
cases = [(loop, n) for n in small] + [(doubling, n) for n in sizes]
expected = {n: oracle(n) for n in sizes}


def python_samples():
    for f, n in cases:
        for k in range(-warm, runs):
            start = perf_counter_ns()
            value = f(n)
            elapsed = perf_counter_ns() - start
            yield f.__name__, n, k, elapsed, value


def node_samples():
    command = ["node", Path(__file__).with_suffix(".cjs"), str(warm), str(runs)]
    output = subprocess.check_output(command, text=True)
    for line in output.splitlines():
        method, n, k, ns, value = line.split()
        yield method, int(n), int(k), int(ns), int(value, 16)


with args.samples.open("w") as raw:
    print("language", "method", "n", "trial", "ns", sep="\t", file=raw)
    print("language", "method", "n", "median_ns", "min_ns", "max_ns", sep="\t")
    for language, source in [("python", python_samples), ("node", node_samples)]:
        rows = source()
        for f, count in cases:
            times = []
            for trial in range(-warm, runs):
                method, n, k, ns, value = next(rows)
                if (method, n, k, value) != (f.__name__, count, trial, expected[count]):
                    raise ValueError((language, method, n, k))
                print(language, method, n, k, ns, sep="\t", file=raw)
                if k >= 0:
                    times.append(ns)
            print(language, method, n, median(times), min(times), max(times), sep="\t")
        if next(rows, None) is not None:
            raise ValueError("unexpected extra samples")
