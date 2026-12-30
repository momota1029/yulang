"""Alternate groups of four runs in each direction on one logical CPU."""
import csv
from contextlib import ExitStack
import os
from pathlib import Path
from statistics import median
from subprocess import PIPE, Popen
import sys

engines = ("base", "plain", "before", "jit")
focus = "--focus" in sys.argv
if focus:
    engines = ("base", "plain")
sessions = 4 if focus else 3
workload = {"bank": "5170300", "bytes": "2200", "bst": "15524"}


def measure(root, count=13):
    assert len(os.sched_getaffinity(0)) == 1
    folder = root / "cases"
    if focus:
        folder = root / "control"
        inputs = [folder / (name + ".yu") for name in workload]
    else:
        inputs = sorted(folder.glob("*.out"))
        assert len(inputs) == count
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("case route engine session pair wall_ns cpu_ns".split())
    for session in range(sessions):
        with ExitStack() as stack:
            jobs = {k: stack.enter_context(Popen(
                [root / ("run-" + k)], text=True, cwd=folder, stdin=PIPE, stdout=PIPE,
                env=dict(os.environ, YUAMI_CACHE="off", YULANG_CACHE="off"))) for k in engines}
            for p in jobs.values():
                assert p.stdout.readline() == "ready\n"
            for src in inputs if session % 2 == 0 else reversed(inputs):
                answer = workload[src.stem] if focus else src.read_text().strip()
                routes = set()
                for p in jobs.values():
                    print(src.stem, file=p.stdin, flush=True)
                    label, route, *_ = p.stdout.readline().split()
                    assert label == "case"
                    routes.add(route)
                assert len(routes) == 1
                for i in range(-1, 6):
                    times = {k: [] for k in jobs}
                    for turn in range(4):
                        for k in engines if (turn+session) % 2 == 0 else reversed(engines):
                            p = jobs[k]
                            p.stdin.write("run\n" * 4)
                            p.stdin.flush()
                            for _ in range(4):
                                wall, cpu, result = p.stdout.readline().strip().split(maxsplit=2)
                                assert result == answer and min(int(wall), int(cpu)) > 0
                                times[k].append((int(wall), int(cpu)))
                    if i >= 0:
                        for k in engines:
                            out.writerow([src.stem, route, k, session, i, *map(median, zip(*times[k]))])
                for p in jobs.values():
                    print("end", file=p.stdin, flush=True)
                    assert p.stdout.readline() == "done\n"
                sys.stdout.flush()
            for p in jobs.values():
                p.stdin.close()
                assert p.wait(timeout=10) == 0


def report(path, count=13):
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == sessions * (3 if focus else count) * len(engines) * 6
    print("clock engine case old_ms new_ms new_over_old min_ratio max_ratio")
    for clock in ("wall_ns", "cpu_ns"):
        for a, b in zip(engines[::2], engines[1::2]):
            for name in sorted({r["case"] for r in rows}):
                def times(tag):
                    return [median(float(r[clock]) for r in rows if r["engine"] == tag
                                   and r["case"] == name and int(r["session"]) == j)/1e6
                            for j in range(sessions)]
                x, y = times(a), times(b)
                ratios = [v/u for u, v in zip(x, y)]
                print(clock, b, name, *(round(t, 6) for t in
                      (median(x), median(y), median(ratios), min(ratios), max(ratios))))


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    measure(path) if path.is_dir() else report(path)
