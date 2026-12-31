"""Compare the same check_at path for three depth-10 inputs in one pair of workers."""

import json
import os
import shutil
import sys
from pathlib import Path
from subprocess import PIPE, Popen
from tempfile import TemporaryDirectory


# Groups 7, 8 and 9 in main-inference/probe.rs each read one generated file.
cases = ("narrow10", "wide10", "duplicate10")


def compare(workers):
    cpu, = os.sched_getaffinity(0)
    for worker in workers:
        if worker.stdout.readline() != "ready\n":
            raise RuntimeError("worker failed")
    for sample in range(4):
        for index, case in enumerate(cases, 7):
            totals = [[0, 0], [0, 0]]
            for chunk in range(4):
                first = (sample + chunk) % 2
                for side in (first, 1 - first):
                    worker = workers[side]
                    worker.stdin.write(f"{index} 4\n")
                    worker.stdin.flush()
                    thread, wall = map(int, worker.stdout.readline().split())
                    totals[side][0] += thread
                    totals[side][1] += wall
            for build, (thread, wall) in zip(("baseline", "candidate"), totals):
                print(json.dumps(dict(sample=sample, case=case, build=build,
                                      cpu=cpu, cpu_ns=thread, wall_ns=wall, count=16)))


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    with TemporaryDirectory(dir=root) as temp:
        inputs = Path(temp) / "inputs"
        shutil.copytree(root / "inputs", inputs)
        for case, dest in zip(cases, ("algebra", "branches", "tuples")):
            shutil.copyfile(root / f"products/{case}.yu", inputs / f"{dest}.yu")
        args = dict(text=True, stdin=PIPE, stdout=PIPE,
                    env=dict(os.environ, YUAMI_WORKLOAD=str(inputs)))
        with Popen([root / "control"], **args) as a, Popen([root / "final"], **args) as b:
            compare((a, b))
        if a.returncode or b.returncode:
            raise RuntimeError("worker exited unsuccessfully")
