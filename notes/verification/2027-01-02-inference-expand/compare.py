"""Run one Prelude per mode and alternate the order at file granularity."""

import csv
import os
import subprocess
import sys
from pathlib import Path
from statistics import median

MODES = ("base", "off", "on")


def order(run, file):
    k = (run + file) % len(MODES)
    seq = MODES if file % 2 == 0 else MODES[::-1]
    return seq[k:] + seq[:k]


def noisy(rows):
    def cost(m, j):
        return sum(
            int(r["elapsed_ns"]) for r in rows if r["mode"] == m and int(r["run"]) == j
        )

    changes = [100 * (cost("on", j) / cost("off", j) - 1) for j in range(1, 4)]
    return abs(median(changes)) <= 10 or max(changes) - min(changes) > 10


def measure(p, cpu):
    workers = {}
    try:
        with (p / "time.csv").open("w") as data:
            for mode in MODES:
                binary = p / "bench" / ("base" if mode == "base" else "trial")
                proc = subprocess.Popen(
                    ["taskset", "-c", cpu, binary],
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    text=True,
                    env=dict(os.environ, YU_TRIAL=mode),
                )
                workers[mode] = proc
                assert proc.stdout.readline().strip() == "ready"
            out = csv.writer(data, lineterminator="\n")
            out.writerow(("run", "file", "turn", "mode", "thread_ns", "elapsed_ns"))
            for run in range(6):
                for i in range(43):
                    for turn, mode in enumerate(order(run, i)):
                        proc = workers[mode]
                        print(i, 1, file=proc.stdin, flush=True)
                        thread, wall = map(int, proc.stdout.readline().split())
                        out.writerow((run, i, turn, mode, thread, wall))
                data.flush()
                print("finished", run, flush=True)
                if run == 3:
                    with (p / "time.csv").open() as current:
                        if not noisy(list(csv.DictReader(current))):
                            break
            for proc in workers.values():
                proc.stdin.close()
                assert proc.wait(timeout=10) == 0
    finally:
        for proc in workers.values():
            if proc.poll() is None:
                proc.kill()
            proc.wait()


if __name__ == "__main__":
    measure(Path(sys.argv[1]), sys.argv[2])
