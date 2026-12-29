"""Alternate the order within each block and check both outputs on every call."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

import extra

ROOT = Path.cwd()
COUNT = 128
CASES = ("variance", "covariance", "wvar", "weighted", "reciprocal")


def compare_runs(folder, libs, cases):
    sys.path.insert(0, str(ROOT / "tools/script-time"))
    import summaries

    def prepare(folder, case, mode):
        if mode == "shuffle":
            return extra.prepare(folder, case)
        return summaries.prepare(folder, case, mode != "all")

    tasks = [(mode, case) for mode in ("prepared", "all", "shuffle") for case in cases
             if mode != "shuffle" or case in CASES[:3]]
    measure(folder, libs, tasks, prepare)


def measure(folder, libs, tasks, prepare):
    sys.path.insert(0, str(ROOT / "tools/script-time"))
    import compare
    from languages import worker

    builds = {}
    for prep in (False, True):
        builds[prep] = []
        for i, lib in enumerate(libs):
            prog = folder / f"worker-{prep}-{i}"
            compare.compile_worker(lib, prog, "invocations.rs", externs=("mimalloc",),
                                   cfgs=("prepared_columns",) if prep else ())
            builds[prep].append(prog)

    os.sched_setaffinity(0, {int(os.environ.get("YUAMI_BENCH_CPU", "8"))})
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("task", "block", "first", "before_0", "before_1", "after_0", "after_1"))
    for mode, case in tasks:
        prep = mode != "all"
        src, expected = prepare(folder, case, mode)
        orders = [0, 1] * (COUNT // 2)
        random.Random(20261229).shuffle(orders)
        with ExitStack() as stack:
            procs = [worker(stack, [exe, src, expected]) for exe in builds[prep]]
            for b, i in enumerate([0, 1, *orders], -2):
                times = [[], []]
                for j in (i, 1-i, 1-i, i):
                    ns = compare.observe(procs[j], 0, 1)
                    assert ns > 0
                    times[j].append(ns)
                out.writerow([mode + "-" + case, b, i, *times[0], *times[1]])
            for p in procs:
                p.stdin.close()
                assert p.wait() == 0
            sys.stdout.flush()


def report(file):
    sys.path.insert(0, str(ROOT / "notes/verification/2026-12-28-paths-time"))
    from summary import describe
    with file.open() as f:
        rows = list(csv.DictReader(f))
    for task in dict.fromkeys(r["task"] for r in rows):
        data = [r for r in rows if r["task"] == task]
        assert [int(r["block"]) for r in data] == list(range(-2, COUNT))
        data = data[2:]
        assert sum(int(r["first"]) for r in data) == COUNT//2
        a, b = [[(int(r[v+"_0"])+int(r[v+"_1"]))/2e6 for r in data]
                for v in ("before", "after")]
        describe(task, a, b, 4)


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off",
                          OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
        with TemporaryDirectory() as tmp:
            compare_runs(Path(tmp), list(map(Path, sys.argv[1:3])), sys.argv[3:] or CASES)
