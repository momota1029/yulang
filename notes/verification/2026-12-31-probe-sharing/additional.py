"""Two additional paired samples on the two statistics programs and wide controls."""
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import sys

pinned, = os.sched_getaffinity(0)
cases = {0: "stationarity", 1: "regression", 4: "wide-array", 5: "wide-tuple", 6: "wide-mixed"}
names = ["baseline", "candidate"]
with ExitStack() as stack:
    workers = {}
    for name, exe in zip(reversed(names), reversed(sys.argv[1:]), strict=True):
        worker = stack.enter_context(subprocess.Popen(
            [Path(exe).resolve()], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
        ))
        if worker.stdout.readline().strip() != "ready":
            raise RuntimeError(name)
        workers[name] = worker
    for sample in [0, 4, 5]:
        for index, case in cases.items():
            count = 1 if index < 2 else 16
            chunks = min(8, count)
            totals = {name: [0, 0] for name in names}
            for chunk in range(chunks):
                order = names if (sample + index + chunk) % 2 == 0 else names[::-1]
                for name in order:
                    worker = workers[name]
                    print(index, count // chunks, file=worker.stdin, flush=True)
                    cpu, wall = map(int, worker.stdout.readline().split())
                    totals[name][0] += cpu
                    totals[name][1] += wall
            for name, (cpu, wall) in totals.items():
                print(json.dumps(dict(sample=sample, case=case, build=name, count=count,
                                      cpu_ns=cpu, wall_ns=wall, cpu=pinned)))
for worker in workers.values():
    if worker.returncode:
        raise RuntimeError(worker.returncode)
