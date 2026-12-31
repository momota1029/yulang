"""Fresh program per request on an existing thread."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
from subprocess import PIPE, Popen
import sys


def once(proc, path):
    print(path, "run", "end", sep="\n", file=proc.stdin, flush=True)
    assert proc.stdout.readline() == "case\tregisters\n"
    wall, cpu, answer = proc.stdout.readline().split("\t")
    assert answer == path.with_suffix(".out").read_text(), path
    assert proc.stdout.readline() == "done\n"
    return int(wall), int(cpu)


def compare(root):
    assert len(os.sched_getaffinity(0)) == 1
    paths = sorted((root / "paths/cases").glob("*.yu"))
    paths += [root / "cases" / f"{key}.yu" for key in ["init", "shared"]]
    assert len(paths) == 14
    labels = ["base", "jit"]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("case session sample first base_ns jit_ns base_cpu_ns jit_cpu_ns".split())
    for session in range(3):
        with ExitStack() as stack:
            jobs = {key: stack.enter_context(Popen([root / ("run-" + key)],
                    text=True, stdin=PIPE, stdout=PIPE)) for key in labels}
            for p in jobs.values():
                assert p.stdout.readline() == "ready\n"
            for i, path in enumerate(paths if session % 2 == 0 else reversed(paths)):
                for sample in range(7):
                    order = labels if (session+i+sample) % 2 == 0 else labels[::-1]
                    pair = {key: once(jobs[key], path) for key in order}
                    writer.writerow([path.stem, session, sample, order[0],
                                     *(pair[k][j] for j in (0, 1) for k in labels)])
            for proc in jobs.values():
                proc.stdin.close()
                assert proc.wait(timeout=10) == 0


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve())
