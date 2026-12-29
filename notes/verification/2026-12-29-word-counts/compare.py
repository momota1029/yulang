"""Run the two-round inputs in a separate output directory, without editing them."""
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

# Results from one execution of the accompanying independent Python functions.
ANSWERS = dict(fib=196418, tak=7, collatz=215063, sieve=9592, mandel=71171,
               msort=964715, trees=32767, words=169153, strings=200010000,
               queens=92, state=0, exit=0, nondet=92)
WARM, KEEP = 5, 10


def program(body, call, n):
    return body + "".join(
        f"my a{i} = clock::now()\nsay: {call}\nmy b{i} = clock::now()\n"
        f"say: b{i}.epoch_nanos - a{i}.epoch_nanos\n"
        for i in range(n)
    )


def prepare(folder, work, names):
    work.mkdir(parents=True, exist_ok=True)
    for name in names:
        src = (folder / "yu" / f"{name}.yu").read_text()
        body, _, ticks = src.partition("my a0 = clock::now()\nsay: ")
        call = ticks.split("\n")[0]
        if program(body, call, 2) != src:
            raise ValueError(f"expected a two-round {name} input")
        (work / f"{name}.yu").write_text(program(body, call, WARM + KEEP))
        pure = body.removeprefix("use std::time::*\n") + f"say: {call}\n"
        (work / f"pure-{name}.yu").write_text(pure)
        (work / f"pure-{name}.out").write_text(str(ANSWERS[name]) + "\n")


def run(binary, path, expected):
    r = subprocess.run([binary, "run", "--depth", "65536", path], text=True,
                       stdout=subprocess.PIPE, timeout=100, check=True,
                       env={**os.environ, "YUAMI_CACHE": "off", "YULANG_CACHE": "off"})
    rows = list(map(int, r.stdout.split()))
    if rows[::2] != [expected] * (WARM + KEEP) or len(rows) != 2 * (WARM + KEEP):
        raise ValueError((binary, path, rows))
    return rows[1::2]


def main():
    folder, work = map(Path, sys.argv[1:3])
    names = sys.argv[5:] or list(ANSWERS)
    prepare(folder, work, names)
    if len(sys.argv) == 3:
        return
    bins = dict(before=sys.argv[3], after=sys.argv[4])
    readings = {}
    with (work / "compare.csv").open("w") as file:
        w = csv.writer(file, lineterminator="\n")
        w.writerow(["pass", "input", "binary", "iteration", "ns"])
        for p in range(3):
            for i, name in enumerate(names):
                order = list(bins) if (i + p) % 2 == 0 else list(reversed(bins))
                for key in order:
                    times = run(bins[key], work / f"{name}.yu", ANSWERS[name])
                    w.writerows((p, name, key, j, x) for j, x in enumerate(times))
                    file.flush()
                    readings.setdefault((name, key), []).extend(times[WARM:])
    for name in names:
        a, b = (median(readings[name, key]) / 1e6 for key in bins)
        print(f"{name:9} {a:8.3f} {b:8.3f} {(b/a-1)*100:+6.2f}%")


if __name__ == "__main__":
    main()
