"""Attribute time to existing solves. No change to restore decisions."""
from pathlib import Path
import csv
import os
import subprocess
import sys

p = Path(sys.argv[1])
cpu = os.environ.get("CPU_MAIN", "10")
workers = {}
try:
    with (p / "cost.log").open("w") as log, (p / "time.csv").open("w") as f:
        for mode in ("off", "clock"):
            proc = subprocess.Popen(["taskset", "-c", cpu, p / "single/test"],
                env=dict(os.environ, YU_BINDERS="extend", YU_CUT="delta", YU_ORIGIN=mode),
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log, text=True)
            workers[mode] = proc
            assert proc.stdout.readline().strip() == "ready"
        out = csv.writer(f, lineterminator="\n")
        out.writerow(("run", "file", "turn", "mode", "thread_ns", "elapsed_ns"))
        for run in range(4):
            for file in range(43):
                order = ("off", "clock") if (run + file) % 2 == 0 else ("clock", "off")
                for turn, mode in enumerate(order):
                    proc = workers[mode]
                    print("measure", run, file, mode, file=log, flush=True)
                    print(file, 1, file=proc.stdin, flush=True)
                    thread, wall = map(int, proc.stdout.readline().split())
                    out.writerow((run, file, turn, mode, thread, wall))
            f.flush()
            print("finished", run, flush=True)
        for proc in workers.values():
            proc.stdin.close()
            assert proc.wait(timeout=10) == 0
finally:
    for proc in workers.values():
        if proc.poll() is None:
            proc.kill()
        proc.wait()
