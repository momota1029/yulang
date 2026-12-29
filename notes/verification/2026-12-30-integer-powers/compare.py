"""Compare exact shifted recurrences using wall-clock intervals inside each process."""
import argparse
import csv
import os
from pathlib import Path
import random
from runpy import run_path
from statistics import median
import subprocess
import sys
import time

D = Path(__file__).resolve().parent
baseline = run_path(str(D.parent / "2026-12-30-recursive-window/compare.py"))


def reference(n, a=1, b=2, sub=False):
    # The direct recurrence. Keep enough earlier terms for both reads.
    width = max(a, b)
    row = [1-i for i in range(width)]
    for i in range(2, n+15):
        x, y = row[a-1], row[b-1]
        row.insert(0, x-y if sub else x+y)
        row.pop()
        if i >= n:
            yield row[0]


def command(exe, source):
    return [exe, "run", "--depth", "65536", source]


def run(args):
    if len(os.sched_getaffinity(0)) != 1:
        raise ValueError("select one CPU")
    rng = random.Random(20261230)
    folder = args.folder.resolve()
    folder.mkdir(exist_ok=True)
    print("| 距離 | 初項 | 処理系 | 中央値 ms | 最短 ms | 最長 ms |")
    print("| --- | ---: | --- | ---: | ---: | ---: |")
    if args.kind == "double":
        pairs = [(1,2,False)]
    else:
        pairs = [(1,d,False) for d in range(1,10)] + [(2,3,True),(7,5,True)]
    if args.short:
        pairs = [(1,1,False),(1,2,False),(2,1,False),(1,2,True),(2,1,True),(1,3,False)]
    with (folder / "times.csv").open("w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["distance", "start", "pass", "engine", "n", "bits", "ns"])
        for a,b,sub in pairs:
            tag = f"{a}{'-' if sub else '+'}{b}"
            for n in args.sizes:
                if not 130 <= n <= 65000:
                    raise ValueError(n)
                expected = list(reference(n,a,b,sub))
                path = folder / f"column-{tag}-{n}.yu"
                source = baseline["source"](n).replace(
                    "f(n-1) + f(n-2)", f"f(n-{a}) {'-' if sub else '+'} f(n-{b})")
                path.write_text(source)
                cmds = {"Yuami": command(args.binary,path)}
                if args.kind == "double":
                    cmds.update({"Rust": [folder / "double",str(n)],
                                 "Node": ["node",D / "double.js",str(n)],
                                 "Python": [sys.executable,"-B",__file__,"--python",str(n)]})
                    if args.peers:
                        cmds["Node"] = ["node",args.peers / "double.js",str(n)]
                        cmds["Python"] = [sys.executable,"-B",args.peers / "double.py",str(n)]
                else:
                    cmds["rolling"] = command(args.rolling,path)
                names = list(cmds)
                times = {k: [] for k in cmds}
                for p in range(args.passes):
                    rng.shuffle(names)
                    for key in names:
                        proc = subprocess.run(cmds[key], check=True, text=True,
                                              stdout=subprocess.PIPE, timeout=90)
                        values = [int(x) for x in proc.stdout.split()]
                        if len(values) != 30 or values[::2] != expected:
                            raise ValueError(n, tag, key)
                        for offset, ns in enumerate(values[1::2]):
                            if ns <= 0:
                                raise ValueError(key, offset, ns)
                            out.writerow([tag,n,p,key,n+offset,expected[offset].bit_length(),ns])
                            if offset >= 5:
                                times[key].append(ns)
                        f.flush()
                for k,t in times.items():
                    print(f"| {tag} | {n} | {k} | {median(t)/1e6:.5f} | "
                          f"{min(t)/1e6:.5f} | {max(t)/1e6:.5f} |", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "--python":
        n = int(sys.argv[2])
        for i in range(15):
            start = time.perf_counter_ns()
            x = baseline["exact"](n+i)[0]
            print(x,time.perf_counter_ns()-start)
    else:
        parser = argparse.ArgumentParser()
        parser.add_argument("kind", choices=("double","shifts"))
        parser.add_argument("folder", type=Path)
        parser.add_argument("binary", type=Path)
        parser.add_argument("sizes", nargs="+", type=int)
        parser.add_argument("--rolling", type=Path)
        parser.add_argument("--peers", type=Path)
        parser.add_argument("--short", action="store_true")
        parser.add_argument("--passes", type=int, default=3)
        run(parser.parse_args())
