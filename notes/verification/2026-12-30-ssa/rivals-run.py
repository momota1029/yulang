"""Warm and measure direct arithmetic on the same three inputs."""
from collections import defaultdict
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys


def run(directory, repeats):
    here = Path(__file__).resolve().parent
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["case", "engine", "pair", "trial", "ns", "result"])
    jobs = [(case, engine) for case in ("branch", "computed", "mixed")
            for engine in ("Node", "Python")]
    for i in range(repeats):
        for case, engine in jobs:
            command = (["node", here / "rivals.js"] if engine == "Node"
                       else [sys.executable, "-B", here / "rivals.py"])
            expect = (directory / (case + "_65536.out")).read_text().strip()
            rows = subprocess.check_output(command + [case], text=True, timeout=30).splitlines()
            assert len(rows) == 6
            for j, row in enumerate(rows):
                ns, answer = row.split()
                assert answer == expect and int(ns) > 0, (case, answer, expect)
                out.writerow([case, engine, i, j, ns, answer])
        jobs.reverse()


def report(path):
    groups = defaultdict(lambda: defaultdict(list))
    for r in csv.DictReader(path.open()):
        if int(r["trial"]) >= 2:
            groups[r["case"], r["engine"]][r["pair"]].append(int(r["ns"]) / 1e6)
    print("case engine pairs median_ms min_ms max_ms")
    for k, data in sorted(groups.items()):
        assert all(len(rows) == 4 for rows in data.values())
        times = [median(rows) for rows in data.values()]
        print(*k, len(times), *(round(x, 6) for x in (median(times), min(times), max(times))))


if __name__ == "__main__":
    d = Path(sys.argv[1])
    if len(sys.argv) == 2:
        report(d)
    else:
        run(d, int(sys.argv[2]))
