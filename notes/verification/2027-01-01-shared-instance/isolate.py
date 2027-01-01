"""Measure the two largest groups in separate ABBA and BAAB blocks."""
import json
import os
import statistics
import subprocess
import sys

# The first two requests in main-inference/probe.rs run a single check.
CASES = ("stationarity", "regression")
ORDER = (0, 1, 1, 0, 1, 0, 0, 1)


def run(old, new):
    cpu, = os.sched_getaffinity(0)
    opts = dict(stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    with subprocess.Popen([old], **opts) as a, subprocess.Popen([new], **opts) as b:
        for worker in (a, b):
            assert worker.stdout.readline().strip() == "ready"
        for index, name in enumerate(CASES):
            for sample in range(4):
                for pos, bit in enumerate(ORDER):
                    side = (sample + bit) % 2
                    worker = (a, b)[side]
                    print(index, 1, file=worker.stdin, flush=True)
                    thread, wall = map(int, worker.stdout.readline().split())
                    print(json.dumps(dict(case=name, sample=sample, step=pos, cpu=cpu,
                                          build=("baseline", "candidate")[side],
                                          cpu_ns=thread, wall_ns=wall)), flush=True)
        for worker in (a, b):
            worker.stdin.close()
            if worker.wait() != 0:
                raise RuntimeError("worker failure")


def report(path):
    with open(path) as f:
        rows = [json.loads(line) for line in f]
    assert len(rows) == 64 and len({r["cpu"] for r in rows}) == 1
    for name in CASES:
        print(name)
        for metric in ("cpu_ns", "wall_ns"):
            changes = []
            for sample in (1, 2, 3):
                group = [r for r in rows if r["case"] == name and r["sample"] == sample]
                assert len(group) == len(ORDER)
                for pos, row in enumerate(group):
                    assert row["step"] == pos
                    assert row["build"] == ("baseline", "candidate")[(sample + ORDER[pos]) % 2]

                def mean(build):
                    return statistics.mean(r[metric] for r in group if r["build"] == build) / 1e6

                a, b = mean("baseline"), mean("candidate")
                delta = (b / a - 1) * 100
                changes.append(delta)
                print(f"{metric} {sample} {a:.3f} {b:.3f} {delta:+.3f}%")
            print(f"median {statistics.median(changes):+.3f}%")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(sys.argv[1])
    else:
        run(*sys.argv[1:])
