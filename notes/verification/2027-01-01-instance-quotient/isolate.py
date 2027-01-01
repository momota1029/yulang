"""Check the stationarity result separately using short ABBA and BAAB blocks."""
import json
import os
import statistics
import subprocess
import sys


def run(old, new):
    cpu, = os.sched_getaffinity(0)
    opts = dict(stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    with subprocess.Popen([old], **opts) as a, subprocess.Popen([new], **opts) as b:
        for worker in (a, b):
            assert worker.stdout.readline().strip() == "ready"
        for sample in range(4):
            for pos, bit in enumerate((0, 1, 1, 0, 1, 0, 0, 1)):
                side = (sample + bit) % 2
                worker = (a, b)[side]
                # Input 0 in main-inference/probe.rs. One whole check per request.
                print("0 1", file=worker.stdin, flush=True)
                thread, wall = map(int, worker.stdout.readline().split())
                print(json.dumps(dict(sample=sample, step=pos, cpu=cpu,
                                      build=("baseline", "candidate")[side],
                                      cpu_ns=thread, wall_ns=wall)), flush=True)
        for worker in (a, b):
            worker.stdin.close()
            if worker.wait() != 0:
                raise RuntimeError("worker failure")


def report(path):
    with open(path) as f:
        rows = [json.loads(line) for line in f]
    assert len(rows) == 32 and len({r["cpu"] for r in rows}) == 1
    for metric in ("cpu_ns", "wall_ns"):
        changes = []
        for sample in (1, 2, 3):
            def mean(build):
                values = [r[metric] for r in rows if r["sample"] == sample and r["build"] == build]
                assert len(values) == 4
                return statistics.mean(values) / 1e6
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
