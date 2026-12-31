"""Use the same workers and batches as probe.rs to add two pairs after a fresh warm-up."""

import json
import os
import subprocess
import sys


def measure(worker, index, count):
    print(index, count, file=worker.stdin, flush=True)
    cpu, wall = map(int, worker.stdout.readline().split())
    return cpu, wall


def extend(first, workers):
    with open(first) as rows:
        samples = [json.loads(line) for line in rows]
    cases = {s["case"]: s["count"] for s in samples}
    cpu, = os.sched_getaffinity(0)
    assert len(cases) == 20 and {s["cpu"] for s in samples} == {cpu}
    for worker in workers:
        assert worker.stdout.readline().strip() == "ready"
    for sample in (0, 4, 5):
        for index, (name, count) in enumerate(cases.items()):
            chunks = min(count, 8)
            assert count % chunks == 0
            totals = [[0, 0], [0, 0]]
            start = (sample + index) % 2
            for chunk in range(chunks):
                for turn in (0, 1):
                    side = (start + chunk + turn) % 2
                    thread, wall = measure(workers[side], index, count // chunks)
                    totals[side][0] += thread
                    totals[side][1] += wall
            for side in (start, 1 - start):
                print(json.dumps(dict(
                    sample=sample, case=name, build=("baseline", "candidate")[side],
                    count=count, cpu_ns=totals[side][0], wall_ns=totals[side][1], cpu=cpu,
                )))


if __name__ == "__main__":
    _, first, old, new = sys.argv
    opts = dict(stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    with subprocess.Popen([old], **opts) as a, subprocess.Popen([new], **opts) as b:
        extend(first, (a, b))
        for p in (a, b):
            p.stdin.close()
            if p.wait() != 0:
                raise RuntimeError("worker failure")
