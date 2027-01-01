"""Bound variance of long inputs while keeping the last-library access order."""
import json
import os
from pathlib import Path
import subprocess
import sys

workers = []
cpu, = os.sched_getaffinity(0)
# Use exactly the order and per-group batches of the first pass.
cases = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    r = json.loads(line)
    assert cases.setdefault(r["case"], r["count"]) == r["count"]
assert len(cases) == 21 and list(cases)[:3] == ["stationarity", "regression", "pcatools"]


def measure(worker, index, count):
    print(index, count, file=worker.stdin, flush=True)
    total, entry = map(int, worker.stdout.readline().split())
    assert 0 < entry <= total
    return total, entry


try:
    for path in sys.argv[2:]:
        worker = subprocess.Popen([path], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        workers.append(worker)
        assert worker.stdout.readline().strip() == "ready"
    assert len(workers) == 2
    for sample in range(6):
        totals = {}
        for turn in range(4):
            for i, (case, count) in enumerate(cases.items()):
                if i >= 3 and turn > 0:
                    continue
                chunks = min(8, count)
                assert count % chunks == 0
                for chunk in range(chunks):
                    first = (sample + turn + i + chunk) % 2
                    for side in [first, 1-first]:
                        # One extra immediate read on the last pass. Keep
                        # it separate from all 43-input sums.
                        names = [case]
                        if turn == 3:
                            names.append("repeat-" + case)
                        for name in names:
                            total, entry = measure(workers[side], i, count // chunks)
                            dst = totals.setdefault((name, side), [0, 0, 0])
                            dst[0] += count // chunks
                            dst[1] += total
                            dst[2] += entry
        for (name, side), (count, total, entry) in totals.items():
            print(json.dumps(dict(sample=sample, case=name, build=["baseline", "candidate"][side],
                                  count=count, cpu_ns=total, entry_ns=entry, cpu=cpu)), flush=True)
    for worker in workers:
        worker.stdin.close()
        assert worker.wait() == 0
finally:
    for worker in workers:
        if worker.poll() is None:
            worker.kill()
            worker.wait()
