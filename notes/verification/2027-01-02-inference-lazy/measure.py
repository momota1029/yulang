"""Interleave workers on one logical CPU. Rotate the lead within each case."""
import csv
import os
from pathlib import Path
from subprocess import PIPE, Popen
import sys

cpu, = os.sched_getaffinity(0)
path = Path(sys.argv[1])
names = ("before", "scan", "index", "fixed")
batch = [1, 1, 1, 3, 2, 1, 12] + [4] * 13 + [5, 5, 4, 3, 3, 1]
confirm = sys.argv[2:] == ["confirm"]
if confirm:
    names = ("before", "fixed")
    batch = [1, 1, 1, 3, 2, 1, 12] + [4] * 13 + [4, 4, 3, 3, 2, 2]
workers = {}
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("cpu sample case build count cpu_ns wall_ns".split())
try:
    for name in names:
        w = Popen([path / name], stdin=PIPE, stdout=PIPE, text=True)
        workers[name] = w
        assert w.stdout.readline().strip() == "ready"
    for sample in range(4):
        for i, count in enumerate(batch):
            totals = {name: [0, 0] for name in names}
            chunks = 16 if confirm and i >= 20 else 4
            for chunk in range(chunks):
                for turn in range(len(names)):
                    side = (sample + i + chunk + (1 if (sample+i) % 2 else -1)*turn) % len(names)
                    name = names[side]
                    w = workers[name]
                    print(i, count, file=w.stdin, flush=True)
                    thread, wall = map(int, w.stdout.readline().split())
                    totals[name][0] += thread
                    totals[name][1] += wall
            for name, ns in totals.items():
                out.writerow([cpu, sample, i, name, chunks * count, *ns])
            sys.stdout.flush()
finally:
    for w in workers.values():
        w.stdin.close()
    statuses = [w.wait() for w in workers.values()]
    assert not any(statuses), statuses
