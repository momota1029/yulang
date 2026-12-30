"""Shorter versions of the higher-order tail recursion, below the JIT threshold."""
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

from rivals import run


def collect(root):
    assert len(os.sched_getaffinity(0)) == 1
    dest = root / "scale"
    dest.mkdir(exist_ok=True)
    src = (root / "cases/tally.yu").read_text()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["n", "engine", "pair", "trial", "ns", "steps"])
    for n in (1024, 2048, 4096, 8192):
        path = dest / f"{n}.yu"
        path.write_text(src.replace("32771", str(n)))
        path.with_suffix(".out").write_text(str(run("tally", n)) + "\n")
        for pair in range(4):
            for version in (("base", "new") if pair % 2 == 0 else ("new", "base")):
                cmd = [root / f"measure-{version}-plain", path, "4"]
                lines = subprocess.check_output(cmd, text=True).splitlines()
                assert len(lines) == 4
                for row in lines:
                    trial, ns, answer, _, _, _, steps, *_ = row.split()
                    assert int(answer) == run("tally", n)
                    assert int(steps) == (n if version == "new" else 0)
                    out.writerow([n, version, pair, trial, ns, steps])


def report(p):
    with p.open() as f:
        rows = list(csv.DictReader(f))
    print("n engine median_ms min_ms max_ms")
    for n in sorted({int(r["n"]) for r in rows}):
        for v in ("base", "new"):
            samples = [median(int(r["ns"]) for r in rows if int(r["n"]) == n
                              and r["trial"] != "0" and r["engine"] == v
                              and int(r["pair"]) == i) for i in range(4)]
            print(n, v, *(round(f(samples) / 1e6, 6) for f in (median, min, max)))


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    collect(p) if p.is_dir() else report(p)
