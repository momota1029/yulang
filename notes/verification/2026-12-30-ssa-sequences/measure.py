"""One fresh process per case, engine and pair. CPU affinity is inherited."""
import csv
from decimal import Decimal
import os
from pathlib import Path
from statistics import median
import subprocess
import sys


ENGINES = ("base-plain", "new-plain", "base-jit", "new-jit", "python", "node")
STATS = "compile plans hits steps requests stops rollbacks native builds reuse build_ns".split()
PAIRS = 4


def measure(root):
    assert len(os.sched_getaffinity(0)) == 1
    here = Path(__file__).resolve().parent
    cases = sorted((root / "cases").glob("*.yu"))
    assert len(cases) == 15
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "engine", "pair", "trial", "ns", "answer", *STATS])
    for path in sorted(cases, key=lambda p: p.stem == "tally"):
        name = path.stem
        expected = Decimal(path.with_suffix(".out").read_text().strip())
        for pair in range(PAIRS):
            for tag in (ENGINES if pair % 2 == 0 else reversed(ENGINES)):
                if tag in ("node", "python"):
                    n = 24
                    cmd = (["node", here / "rivals.js"] if tag == "node" else
                           [sys.executable, "-B", here / "rivals.py"]) + [name]
                else:
                    # The old higher-order tail example takes seconds per call.
                    n = 1 if name == "tally" and tag.startswith("base") else 8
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
                        steps = 32771 if tag.startswith("new") else 0
                        assert r["steps"] == steps and r["rollbacks"] == 0, (name, tag, r)
                        assert r["requests"] == (steps if name == "send" else 0)
                        assert r["native"] == (steps if tag == "new-jit" else 0), (name, tag, r)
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
                if phase == "warm" and name == "tally" and tag.startswith("base"):
                    continue
                values = [xs[0] if phase == "first" else median(xs[len(xs)//2:]) for xs in table]
                out.writerow([name, tag, phase, *(f"{f(values)/1e6:.6f}" for f in (median, min, max))])


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    measure(p) if p.is_dir() else report(p)
