"""Alternate the two JITs, including code generation on each Yuami VM."""
from pathlib import Path
from collections import defaultdict
from statistics import median
import csv
import os
import subprocess
import sys


def run(directory, hot):
    assert len(os.sched_getaffinity(0)) == 1
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case engine pair trial ns result".split())
    here = Path(__file__).resolve().parent
    pairs = [(case, engine) for case in ("branch", "mixed", "computed")
             for engine in ("Node", "jit")]
    for i in range(8):
        for case, engine in pairs:
            stem = directory / (case + "_65536")
            expected = stem.with_suffix(".out").read_text().strip()
            job = ([hot, stem.with_suffix(".yu")] if engine == "jit"
                   else ["node", here / "rivals.js", case, "72"])
            lines = subprocess.check_output(job, text=True, timeout=60,
                env=dict(os.environ, YULANG_CACHE="off", YUAMI_CACHE="off")).splitlines()
            if engine == "jit":
                assert lines[-1].split()[2] == "65536"
                lines = lines[1:-1]
            assert len(lines) == 72
            for j, line in enumerate(lines):
                ns, result = line.split()
                assert int(ns) > 0 and result == expected
                out.writerow([case, engine, i, j, ns, result])
        pairs.reverse()


def report(p):
    groups = defaultdict(lambda: defaultdict(list))
    for row in csv.DictReader(p.open()):
        if int(row["trial"]) >= 48:
            groups[row["case"], row["engine"]][row["pair"]].append(int(row["ns"]) / 1e6)
    print("case engine pairs median_ms min_ms max_ms")
    for k, pairs in sorted(groups.items()):
        assert len(pairs) == 8 and all(len(rows) == 24 for rows in pairs.values())
        data = [median(rows) for rows in pairs.values()]
        print(*k, len(data), *(round(v, 6) for v in (median(data), min(data), max(data))))


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if len(sys.argv) == 2:
        report(p)
    else:
        run(p, sys.argv[2])
