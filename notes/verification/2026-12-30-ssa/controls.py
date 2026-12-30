"""Longer trials of the 16 common programs. Use the CLI's target selection."""
import csv
from collections import defaultdict
from decimal import Decimal
import os
from pathlib import Path
import random
from statistics import geometric_mean, median
import subprocess
import sys


def prepare(dst, src):
    dst.mkdir()
    for name in "bank bfs bigint bst bytes concat errors evaltree gcd gen harmonic knapsack life log route wordcount".split():
        setup, tail = (src / (name + ".yu")).read_text().split("my a0_ = clock::now()\n")
        line = tail.splitlines()[0]
        assert line.startswith("say:")
        (dst / (name + ".yu")).write_text(setup + line + "\n")


def run(root, daily, engines):
    assert len(os.sched_getaffinity(0)) == 1
    expected = {row["case"]: row["result"] for row in csv.DictReader(daily.open()) if row["engine"] == "base"}
    names = sorted(p.stem for p in root.glob("*.yu"))
    rand = random.Random(245)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case pair engine route trial ns cpu_ns".split())
    for i in range(8):
        rand.shuffle(names)
        commands = "".join(name + "\n" + "run\n"*72 + "end\n" for name in names)
        for tag in list(engines) if i%2 == 0 else reversed(engines):
            output = subprocess.check_output([engines[tag]], cwd=root, text=True,
                timeout=90, input=commands, env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off"))
            rows = iter(output.splitlines())
            assert next(rows) == "ready"
            for name in names:
                label, route, *_ = next(rows).split("\t")
                assert label == "case"
                for j in range(72):
                    ns, cpu, value = next(rows).split("\t")
                    assert Decimal(value) == Decimal(expected[name]), (name, value, expected[name])
                    assert int(ns) > 0 and int(cpu) > 0
                    out.writerow([name, i, tag, route, j, ns, cpu])
                assert next(rows) == "done"
            assert next(rows, None) is None
            sys.stdout.flush()


def report(path):
    data = defaultdict(lambda: defaultdict(list))
    ratios = defaultdict(list)
    summary = {}
    for row in csv.DictReader(path.open()):
        if int(row["trial"]) >= 48:
            for k in ("ns", "cpu_ns"):
                data[row["case"], k, row["engine"]][row["pair"]].append(int(row[k])/1e6)
    print("case timer engine median_ms min_ms max_ms")
    for key, pairs in sorted(data.items()):
        assert len(pairs) == 8 and all(len(v) == 24 for v in pairs.values())
        values = list(map(median, pairs.values()))
        summary[key] = median(values)
        print(*key, *(round(x, 6) for x in (median(values), min(values), max(values))))
    for (name, k, tag), v in summary.items():
        if tag in ("plain", "jit"):
            old = "base" if tag == "plain" else "before"
            ratios[k, tag].append(v / summary[name, k, old])
    for key, values in sorted(ratios.items()):
        assert len(values) == 16
        print("geomean", *key, round(geometric_mean(values), 5))


if __name__ == "__main__":
    p = Path(sys.argv[1]).resolve()
    if len(sys.argv) == 2:
        report(p)
    elif sys.argv[2] == "inputs":
        prepare(p, Path(sys.argv[3]))
    else:
        run(p, Path(sys.argv[2]), {k: Path(v).resolve() for k, v in (a.split("=", 1) for a in sys.argv[3:])})
