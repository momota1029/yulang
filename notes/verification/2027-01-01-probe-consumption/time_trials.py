"""Interleave three builds for parallel and composed calls in 1, 16 and 64 declarations."""
from itertools import permutations
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys


def run(tree, paths):
    cpu, = os.sched_getaffinity(0)
    order = list(dict.fromkeys(json.loads(row)["case"] for row in
                               (tree / "paired.jsonl").read_text().splitlines()))
    assert len(order) == 21 and order[7] == "algebra"
    work = tree / "scale"
    work.mkdir(exist_ok=True)
    cases = sorted((tree / "trials").glob("*.yu"))
    assert len(cases) == 6 and len(paths) == 3
    for i, slot in enumerate(order[7:20]):
        shutil.copyfile(cases[i % len(cases)], work / f"{slot}.yu")
    builds = ["baseline", "replay", "guard"]
    orders = list(permutations(builds))
    workers = {}
    try:
        for name, path in zip(builds, paths, strict=True):
            worker = subprocess.Popen([path], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                      env=dict(os.environ, YUAMI_WORKLOAD=str(work)), text=True)
            workers[name] = worker
            assert worker.stdout.readline().strip() == "ready"
        for sample in range(4):
            for i, case in enumerate(cases, 7):
                costs = {name: 0 for name in builds}
                for order in orders:
                    for build in order:
                        w = workers[build]
                        print(i, 4, file=w.stdin, flush=True)
                        total, entry = map(int, w.stdout.readline().split())
                        assert 0 < entry <= total
                        costs[build] += total
                for build, total in costs.items():
                    print(json.dumps(dict(sample=sample, case=case.stem, build=build,
                                          count=24, cpu_ns=total, cpu=cpu)))
        for w in workers.values():
            w.stdin.close()
            assert w.wait() == 0
    finally:
        for w in workers.values():
            if w.poll() is None:
                w.kill()
                w.wait()


def summary(path):
    rows = [json.loads(s) for s in path.read_text().splitlines()]
    costs = {(r["case"], r["sample"], r["build"]): r["cpu_ns"]/r["count"]/1e6 for r in rows}
    assert len(costs) == len(rows) == 72 and len({r["cpu"] for r in rows}) == 1
    for case in sorted({r["case"] for r in rows}):
        old = [costs[case, i, "baseline"] for i in range(1, 4)]
        for build in ["replay", "guard"]:
            new = [costs[case, i, build] for i in range(1, 4)]
            ratios = [100*(y/x-1) for x, y in zip(old, new)]
            print(case, build, f"{median(old):.3f} → {median(new):.3f}",
                  f"{median(ratios):+.2f}% [{min(ratios):+.2f}, {max(ratios):+.2f}]")


if len(sys.argv) == 2:
    summary(Path(sys.argv[1]))
else:
    run(Path(sys.argv[1]), sys.argv[2:])
