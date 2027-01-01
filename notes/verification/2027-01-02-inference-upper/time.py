"""Time uninstrumented release workers, on one CPU, using probe.rs's 20 groups."""
import csv
import itertools
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

p = Path(sys.argv[1])
inputs = {}
for line in Path("notes/verification/2026-12-31-main-inference/result.jsonl").read_text().splitlines():
    row = json.loads(line)
    assert inputs.setdefault(row["case"], row["count"]) == row["count"]
assert len(inputs) == 20
sides = ("before", "seed", "equal")
orders = list(itertools.permutations(sides))
assert len(os.sched_getaffinity(0)) == 1
workers = {}
changes = {pair: [] for pair in itertools.combinations(sides, 2)}
try:
    for side in sides:
        proc = subprocess.Popen([p / "bench" / side], text=True,
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        workers[side] = proc
        assert proc.stdout.readline().strip() == "ready"
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["sample", "case", "count", "first", "clock", *sides])
    for sample in range(6):
        wall = dict.fromkeys(sides, 0)
        for i, (case, n) in enumerate(inputs.items()):
            totals = {side: [0, 0] for side in sides}
            chunks = min(n, 8)
            assert n % chunks == 0
            for j in range(chunks):
                order = orders[(sample+i+j) % len(orders)]
                for side in order:
                    child = workers[side]
                    print(i, n//chunks, file=child.stdin, flush=True)
                    cpu_ns, wall_ns = map(int, child.stdout.readline().split())
                    totals[side][0] += cpu_ns
                    totals[side][1] += wall_ns
                    wall[side] += wall_ns/n
            for k, clock in enumerate(["cpu_ns", "wall_ns"]):
                out.writerow([sample, case, n, orders[(sample+i)%6][0], clock,
                              *(totals[side][k] for side in sides)])
            sys.stdout.flush()
        if sample:
            for (a, b), values in changes.items():
                values.append(wall[b]/wall[a] - 1)
        # Up to two more paired samples for small or noisy differences.
        if sample == 3 and all(abs(median(v)) > .1 and max(v)-min(v) < .1
                               for v in changes.values()):
            break
finally:
    for proc in workers.values():
        proc.stdin.close()
    for proc in workers.values():
        assert proc.wait() == 0
