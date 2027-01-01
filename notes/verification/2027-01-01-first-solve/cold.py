"""Interleave different standard environments even at sample boundaries."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys

cpu, = os.sched_getaffinity(0)
cases = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    r = json.loads(line)
    assert cases.setdefault(r["case"], r["count"]) == r["count"]
assert len(cases) == 21 and list(cases)[:3] == ["stationarity", "regression", "pcatools"]
names = list(cases)
workers = []
builds = ["baseline", "candidate", "hybrid"][:len(sys.argv)-2]
assert len(builds) in (2, 3)
orders = list(itertools.permutations(range(len(builds))))


def measure(i, count, sequence):
    name = names[i]
    for side in orders[sequence % len(orders)]:
        w = workers[side]
        print(i, count, file=w.stdin, flush=True)
        total, entry = map(int, w.stdout.readline().split())
        assert 0 < entry <= total
        report = sums.setdefault((name, side), [0, 0, 0])
        report[0] += count
        report[1] += total
        report[2] += entry


try:
    for path in sys.argv[2:]:
        worker = subprocess.Popen([path], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        workers.append(worker)
        assert worker.stdout.readline().strip() == "ready"
    assert len(workers) == len(builds)
    for sample in range(6 if len(workers) == 2 else 7):
        sums = {}
        # Each stats visit follows a different library. The three-build
        # run uses all six orders once per input after warm-up.
        for turn in range(2 if len(workers) == 2 else 1):
            for j, i in enumerate([0, 2, 1, 2]):
                measure(i, 1, sample + turn + j)
        for i in range(3, len(names)):
            count = cases[names[i]]
            chunks = min(8, count)
            assert count % chunks == 0
            for chunk in range(chunks):
                measure(i, count // chunks, sample + i + chunk)
        for (name, side), (count, total, entry) in sums.items():
            print(json.dumps(dict(sample=sample, case=name, build=builds[side],
                                  count=count, cpu_ns=total, entry_ns=entry, cpu=cpu)), flush=True)
    for worker in workers:
        worker.stdin.close()
        assert worker.wait() == 0
finally:
    for worker in workers:
        if worker.poll() is None:
            worker.kill()
            worker.wait()
