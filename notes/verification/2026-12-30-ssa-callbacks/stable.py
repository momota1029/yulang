"""Keep one process per binary and alternate short blocks on one logical CPU."""
import csv
from contextlib import ExitStack
from decimal import Decimal
import os
from pathlib import Path
from statistics import median, geometric_mean
import subprocess
import sys


def blocks(root):
    assert len(os.sched_getaffinity(0)) == 1
    if "--wordcount" in sys.argv:
        src = root / "control"
        expected = {"wordcount": Decimal(8250)}
    else:
        src = root / "cases"
        expected = {p.stem: Decimal(p.read_text().strip()) for p in src.glob("*.out")}
        assert len(expected) == 15
    names = sorted(expected)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case engine pair ns cpu_ns".split())
    with ExitStack() as stack:
        engines = {}
        for tag in ("base", "plain", "before", "jit"):
            p = stack.enter_context(subprocess.Popen(
                [root / ("run-" + tag)], cwd=src, text=True,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off")))
            assert p.stdout.readline() == "ready\n"
            engines[tag] = p
        for name in names:
            routes = set()
            for p in engines.values():
                print(name, file=p.stdin, flush=True)
                label, route, *_ = p.stdout.readline().split()
                assert label == "case"
                routes.add(route)
            assert len(routes) == 1
            for i in range(-2, 8):
                samples = {tag: [] for tag in engines}
                for k in range(6):
                    for tag in (engines if k % 2 == 0 else reversed(engines)):
                        p = engines[tag]
                        p.stdin.write("run\n" * 4)
                        p.stdin.flush()
                        for _ in range(4):
                            ns, cpu, result = p.stdout.readline().split()
                            assert Decimal(result) == expected[name] and min(int(ns), int(cpu)) > 0
                            samples[tag].append((int(ns), int(cpu)))
                if i >= 0:
                    for tag, trials in samples.items():
                        out.writerow([name, tag, i, *map(median, zip(*trials))])
            for p in engines.values():
                print("end", file=p.stdin, flush=True)
                assert p.stdout.readline() == "done\n"
        for p in engines.values():
            p.stdin.close()
            assert p.wait(timeout=10) == 0


def report(path):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == (1 if "--wordcount" in sys.argv else 15) * 4 * 8
    print("timer engine case old_ms new_ms median_ratio min_ratio max_ratio")
    for timer in ("ns", "cpu_ns"):
        for old, new in (("base", "plain"), ("before", "jit")):
            ratios = []
            for name in sorted({r["case"] for r in rows}):
                table = {(r["engine"], int(r["pair"])): float(r[timer]) / 1e6
                         for r in rows if r["case"] == name}
                a, b = [[table[tag, i] for i in range(8)] for tag in (old, new)]
                change = [y/x for x, y in zip(a, b)]
                ratios.append(median(b)/median(a))
                print(timer, new, name, *(round(x, 6) for x in
                      (median(a), median(b), median(change), min(change), max(change))))
            print("geomean", timer, new, round(geometric_mean(ratios), 5))


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    blocks(path) if path.is_dir() else report(path)
