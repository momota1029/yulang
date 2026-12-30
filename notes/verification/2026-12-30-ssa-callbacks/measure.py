"""One fresh process per case, engine and pair. CPU affinity is inherited."""
import csv
from decimal import Decimal
import os
from pathlib import Path
from statistics import median
import subprocess
import sys


PRIOR = "--prior" in sys.argv
ENGINES = ("base-plain", "new-plain", "base-jit", "new-jit") + (() if PRIOR else ("python", "node"))
STATS = "compile plans hits steps requests stops rollbacks native builds reuse build_ns".split()
PAIRS = 2 if PRIOR else 4


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    here = Path(__file__).resolve().parent
    cases = sorted((root / ("cases" if PRIOR else "targets")).glob("*.yu"))
    assert len(cases) == 15
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "engine", "pair", "trial", "ns", "answer", *STATS])
    for path in cases:
        name = path.stem
        expected = Decimal(path.with_suffix(".out").read_text().strip())
        for pair in range(PAIRS):
            for tag in (ENGINES if pair % 2 == 0 else reversed(ENGINES)):
                if tag in ("node", "python"):
                    n = 24
                    cmd = (["node", here / "rivals.js"] if tag == "node" else
                           [sys.executable, "-B", here / "rivals.py"]) + [name]
                else:
                    n = 8
                    cmd = [root / ("measure-" + tag), path]
                lines = subprocess.check_output([*cmd, str(n)], text=True).splitlines()
                assert len(lines) == n
                for trial, line in enumerate(lines):
                    index, ns, answer, *stats = line.split()
                    assert Decimal(answer) == expected and int(ns) > 0 and int(index) == trial
                    if tag in ("node", "python"):
                        stats = [""] * len(STATS)
                    else:
                        r = dict(zip(STATS, map(int, stats), strict=True))
                        nitems = 1025 if name in ("rec", "wrap", "right") else 32771
                        steps = 25002 if name == "cut" else nitems
                        requests = {"branch": nitems-32, "multi": 2*nitems}.get(name, steps)
                        if name in ("sum", "dots", "partial", "right", "reverse", "wrap", "num"):
                            requests = 0
                        if PRIOR:
                            requests = steps if name == "send" else 0
                        elif tag.startswith("base"):
                            steps = requests = 0
                        stop = int(name == "cut" and steps > 0)
                        assert (r["steps"], r["requests"], r["stops"], r["rollbacks"]) == (
                            steps, requests, stop, 0), (name, tag, r)
                        native = steps if tag.endswith("-jit") and nitems >= 32768 else 0
                        if stop and r["builds"]:
                            native -= 2048
                        assert r["native"] == native, (name, tag, r)
                    out.writerow([name, tag, pair, index, ns, answer, *stats])
                sys.stdout.flush()


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    names = sorted({r["case"] for r in rows})
    assert len(names) == 15
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(["case", "engine", "phase", "median_ms", "min_ms", "max_ms"])
    for name in names:
        for tag in ENGINES:
            table = [[] for _ in range(PAIRS)]
            for r in rows:
                if (name, tag) == (r["case"], r["engine"]):
                    table[int(r["pair"])].append(int(r["ns"]))
            for phase in ("first", "warm"):
                values = [xs[0] if phase == "first" else median(xs[len(xs)//2:]) for xs in table]
                out.writerow([name, tag, phase, *(f"{f(values)/1e6:.6f}" for f in (median, min, max))])


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    measure(p) if p.is_dir() else report(p)
