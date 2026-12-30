"""Time creation and use of the same 100 accounts or 1500 log lines."""
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import time


def bank():
    xs = [(i, 1000, 0) for i in range(100)]
    for k in range(5000):
        i, j, m = k*37 % 100, (k*61+1) % 100, k % 50
        p, q = xs[i], xs[j]
        if p[1] > m-1 and i != j:
            xs[i] = (i, p[1]-m, p[2]+1)
            xs[j] = (j, q[1]+m, q[2]+1)
    return sum(i*b+c for i, b, c in xs)


def log():
    text = "\n".join(f"2026-12-30 level={'INFO' if i%7 else 'ERROR'} ms={i*37%500} path=/a/b"
                     for i in range(1500))
    v = 0
    for row in text.split("\n"):
        p = row.split(" ")
        if p[1] == "level=ERROR":
            v += int(p[2].split("=")[1])
    return v


def run(d, name, engine):
    if engine in ("python", "node"):
        cmd = ([sys.executable, "-B", __file__] if engine == "python" else
               ["node", Path(__file__).with_suffix(".js")])
        rows = subprocess.check_output([*cmd, name], text=True).splitlines()
    else:
        rows = subprocess.check_output(
            [d / ("run-" + engine)], cwd=d / "control", text=True,
            env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off"),
            input=name + "\n" + "run\n"*48 + "end\n").splitlines()
        assert rows[0] == "ready" and rows[1].startswith("case") and rows[-1] == "done"
        rows = rows[2:-1]
    assert len(rows) == 48
    for row in rows:
        ns, *_, answer = map(int, row.split())
        assert answer == {"bank": 5170300, "log": 52795}[name]
        yield ns


def compare(root):
    assert len(os.sched_getaffinity(0)) == 1
    engines = ["plain", "jit", "python", "node"]
    with (root/"everyday.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["case", "engine", "pair", "trial", "ns"])
        print("case engine median_ms min_ms max_ms")
        for case in ("bank", "log"):
            times = {e: [] for e in engines}
            for pair in range(4):
                for engine in (engines if pair % 2 == 0 else reversed(engines)):
                    ns = list(run(root, case, engine))
                    w.writerows([case, engine, pair, i, t] for i, t in enumerate(ns))
                    times[engine].append(median(ns[24:]))
            for engine, ns in times.items():
                print(case, engine, *(f"{f(ns)/1e6:.6f}" for f in (median, min, max)))


if __name__ == "__main__":
    arg = sys.argv[1]
    if arg in ("bank", "log"):
        test = bank if arg == "bank" else log
        for _ in range(48):
            t = time.perf_counter_ns()
            answer = test()
            print(time.perf_counter_ns()-t, answer)
    else:
        compare(Path(arg).resolve())
