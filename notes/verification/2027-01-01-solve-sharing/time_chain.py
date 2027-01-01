"""Check a single generated program with the ordinary timing workers."""

import json
import os
import shutil
import sys
from pathlib import Path
from subprocess import PIPE, Popen
from tempfile import TemporaryDirectory


def measure(worker):
    # Group 7 is the first generated input, a single file.
    worker.stdin.write("7 1\n")
    worker.stdin.flush()
    cpu, wall = map(int, worker.stdout.readline().split())
    return cpu, wall


def compare(workers):
    cpu, = os.sched_getaffinity(0)
    for worker in workers:
        if worker.stdout.readline() != "ready\n":
            raise RuntimeError("worker failed")
    for sample in range(4):
        totals = [[0, 0], [0, 0]]
        for chunk in range(4):
            first = (sample + chunk) % 2
            for side in (first, 1 - first):
                thread, wall = measure(workers[side])
                totals[side][0] += thread
                totals[side][1] += wall
        for build, (thread, wall) in zip(("baseline", "candidate"), totals):
            print(json.dumps(dict(sample=sample, case="callwrite_512", build=build,
                                  cpu=cpu, cpu_ns=thread, wall_ns=wall, count=4)))


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    with TemporaryDirectory(dir=root) as temp:
        inputs = Path(temp) / "inputs"
        shutil.copytree(root / "inputs", inputs)
        shutil.copyfile(root / "chains/callwrite_512.yu", inputs / "algebra.yu")
        env = dict(os.environ, YUAMI_WORKLOAD=str(inputs))
        args = dict(text=True, stdin=PIPE, stdout=PIPE, env=env)
        with Popen([root / "control"], **args) as a, Popen([root / "final"], **args) as b:
            compare((a, b))
        if a.returncode or b.returncode:
            raise RuntimeError("worker exited unsuccessfully")
