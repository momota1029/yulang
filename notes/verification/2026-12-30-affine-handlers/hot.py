"""Compare sustained runs, charging every fresh VM for its machine code."""
import csv
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
from collections import defaultdict

cases = {"first": "first_65536_32768_0", "reply": "reply_65536_65535", "skip": "skip_65536_49152"}


def run(d, plain="plain", jit="jit"):
    binaries = {"plain": plain, "jit": jit}
    assert len(os.sched_getaffinity(0)) == 1
    here = Path(__file__).resolve().parent
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case engine pair trial ns result".split())
    order = [(case, engine) for case in cases for engine in ("plain", "jit", "Python", "Node")]
    for i in range(6):
        for case, tag in order:
            stem = d / "timed" / cases[case]
            answer = stem.with_suffix(".out").read_text().strip()
            if tag == "Node":
                cmd = ["node", here / "rivals.js", case]
            elif tag == "Python":
                cmd = [sys.executable, "-B", here / "rivals.py", case]
            else:
                cmd = [d / ("hot-" + binaries[tag]), stem.with_suffix(".yu")]
            rows = subprocess.check_output(cmd, text=True, timeout=60,
                env=dict(os.environ, YULANG_CACHE="off", YUAMI_CACHE="off")).splitlines()
            if tag in ("plain", "jit"):
                assert int(rows[-1].split()[2]) > 0 if tag == "jit" else int(rows[-1].split()[2]) == 0
                rows = rows[1:-1]
            assert len(rows) == 72
            for j, row in enumerate(rows):
                ns, value = row.split()
                assert value == answer and int(ns) > 0, (tag, case, value, answer)
                out.writerow([case, tag, i, j, ns, value])
        order.reverse()


def report(path):
    data = defaultdict(lambda: defaultdict(list))
    for row in csv.DictReader(path.open()):
        if int(row["trial"]) >= 48:
            data[row["case"], row["engine"]][row["pair"]].append(int(row["ns"]) / 1e6)
    print("case engine pairs median_ms min_ms max_ms")
    for k, pairs in sorted(data.items()):
        assert len(pairs) == 6 and all(len(v) == 24 for v in pairs.values())
        values = list(map(median, pairs.values()))
        print(*k, 6, *(round(v, 6) for v in (median(values), min(values), max(values))))


if __name__ == "__main__":
    p = Path(sys.argv[1])
    if p.is_dir():
        run(p, *sys.argv[2:])
    else:
        report(p)
