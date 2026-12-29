"""Compare a batch of independent answers. Each competing loop does O(n) work per item."""
import argparse
from functools import cache
from pathlib import Path
import csv
import os
import random
from statistics import median
import subprocess

WARM = 5
KEPT = 10
N = 4096
HERE = Path(__file__).resolve().parent

TREE = """my value n = if n < 2: n else: value(n-1) + value(n-2)"""
LOOP = """my next(n:int,a:int,b:int):int =
    if n == 0: a
    else: next(n-1,b,a+b)
my value n = next(n,0,1)"""


@cache
def value(n):
    return n if n < 2 else value(n-1) + value(n-2)


def expected(i):
    return sum(value(3 + (k*k*313 + 17*k) % 53)
               for k in range(i, i+N))


def yuami(kind):
    # The offset changes between runs. Prepare enough inputs once.
    source = f"""use std::time::*
{TREE if kind == "tree" else LOOP}
my xs = (0..<{N+WARM+KEPT}).map: \\i -> 3+std::int::mod(i*i*313+17*i,53)
my total start =
    (start..<(start+{N})).fold 0: \\s i -> s + value xs[i]
"""
    for i in range(WARM + KEPT):
        source += f"""my begin{i} = clock::now()
my z{i} = total {i}
my end{i} = clock::now()
say z{i}
say: end{i}.epoch_nanos - begin{i}.epoch_nanos
"""
    return source


def run(folder, versions, pilot, sources=HERE):
    assert len(os.sched_getaffinity(0)) == 1
    folder.mkdir(exist_ok=True)
    cmds = {}
    for label, exe in versions:
        for kind in ("tree", "loop"):
            src = folder / (kind + ".yu")
            src.write_text(yuami(kind))
            cmds[label + "-" + kind] = [exe, "run", "--depth", "65536", src]
    for label, cmd in [
        ("C", [folder / "linear-c"]), ("Rust", [folder / "linear-rs"]),
        ("OCaml", [folder / "linear-ml"]), ("Node", ["node", sources / "linear.js"]),
        ("R", ["Rscript", "--vanilla", sources / "linear.R"]),
        ("Python", ["python3", "-B", sources / "linear.py"]),
    ]:
        cmds[label] = cmd
    answers = [expected(i) for i in range(WARM + KEPT)]
    assert max(answers) < 2**53
    names = list(cmds)
    rng = random.Random(20261230)
    times = {name: [] for name in names}
    with (folder / "raw.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["pass", "engine", "offset", "answer", "ns"])
        for p in range(1 if pilot else 5):
            rng.shuffle(names)
            for name in names:
                proc = subprocess.run(cmds[name], stdout=subprocess.PIPE,
                                      timeout=25, check=True, text=True)
                values = [int(word) for word in proc.stdout.split()]
                if values[::2] != answers or len(values) != 2*len(answers):
                    raise ValueError(name, values[:4], answers[:2])
                for i, ns in enumerate(values[1::2]):
                    assert ns > 0
                    out.writerow([p, name, i, answers[i], ns])
                    if i >= WARM:
                        times[name].append(ns)
                f.flush()
    print("| 処理系 | 中央値 ms | 最短 ms | 最長 ms |")
    print("| --- | ---: | ---: | ---: |")
    for name, rows in times.items():
        print(f"| {name} | {median(rows)/1e6:.4f} | {min(rows)/1e6:.4f} | {max(rows)/1e6:.4f} |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("versions", nargs="+")
    parser.add_argument("--sources", type=Path, default=HERE)
    parser.add_argument("--pilot", action="store_true")
    args = parser.parse_args()
    engines = [x.split("=", 1) for x in args.versions]
    run(args.folder.resolve(), engines, args.pilot, args.sources.resolve())
