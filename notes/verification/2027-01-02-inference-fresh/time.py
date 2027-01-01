"""Rotate three long-lived workers. The last three inputs always use a fresh Prelude."""
import csv
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys

p = Path(sys.argv[1])
inputs = {}
for line in Path("notes/verification/2027-01-01-inference-entry/final.jsonl").read_text().splitlines():
    row = json.loads(line)
    inputs[row["case"]] = row["count"]
assert len(inputs) == 27 and all(k.startswith("cold-") for k in list(inputs)[-3:])
sides = ("control", "graph", "final")
orders = list(itertools.permutations(sides))
assert len(os.sched_getaffinity(0)) == 1
workers = {}
try:
    for side in sides:
        proc = subprocess.Popen([p / "bench" / (side + "-fresh")], text=True,
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        workers[side] = proc
        assert proc.stdout.readline().strip() == "ready"
    out=csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["sample","case","count","first","clock","control","graph","final"])
    for sample in range(6):
        # Keep adjacent visits close in time and vary the starting order.
        for i, (case, n) in enumerate(inputs.items()):
            totals = {side:[0,0] for side in sides}
            chunks = min(n, 8)
            assert n % chunks == 0
            for j in range(chunks):
                order = orders[(sample+i+j) % len(orders)]
                for side in order:
                    child = workers[side]
                    print(i, n//chunks, file=child.stdin, flush=True)
                    cpu, wall = map(int, child.stdout.readline().split())
                    totals[side][0] += cpu
                    totals[side][1] += wall
            for k, clock in enumerate(["cpu_ns", "wall_ns"]):
                out.writerow([sample, case, n, orders[(sample+i)%6][0], clock,
                              *(totals[side][k] for side in sides)])
            sys.stdout.flush()
finally:
    for proc in workers.values():
        proc.stdin.close()
    for proc in workers.values():
        assert proc.wait()==0
