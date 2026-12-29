"""Rotate seven implementations on prepared arrays, with checked scalar reductions."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

D = Path(__file__).resolve().parent
NAMES = ["Yuami", "NumPy", "R", "V8", "OCaml", "Rust", "C"]
WARM, RUNS = 14, 84
CASES = ("mask", "vary", "take")
N = 200000


def run(folder, lib):
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      YUAMI_CACHE="off", YULANG_CACHE="off")
    sys.path.insert(0, str(D.parent / "2026-12-29-conditional-counts"))
    sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
    import numpy as np
    import compare
    from languages import worker
    import counts
    import delta

    compare.compile_worker(lib, folder / "yu", "invocations.rs", externs=("mimalloc",),
                           cfgs=("prepared_columns",))
    shutil.copy(D / "sum.ml", folder)
    for cmd in (["cc", "-O3", "-march=native", "-std=c11", D / "sum.c", "-o", "c"],
                ["rustc", "-O", "-C", "target-cpu=native", "--edition=2024", D / "sum.rs", "-o", "rs"],
                ["ocamlopt", "-O3", "unix.cmxa", "sum.ml", "-o", "ml"]):
        subprocess.run(cmd, cwd=folder, check=True)

    os.sched_setaffinity(0, {8})
    ids = np.arange(N)
    x = 0.25 * (ids % 1021) - 112.0
    tasks = [lambda: np.count_nonzero(x > 0.0),
             lambda: np.sum(ids, where=x > 0.0, initial=17),
             lambda: np.sum(x, where=x > 0.0, initial=17.0)]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "block", "position", "name", "ns"])
    for op, task in enumerate(CASES):
        prepare = (counts, counts, delta)[op].prepare
        src, out = prepare(folder, task, "prepared")
        expect = float(out.read_text().splitlines()[-1])
        args = [str(op), str(expect)]
        numpy_fn = tasks[op]

        def numpy():
            t = time.perf_counter_ns()
            p = numpy_fn()
            ns = time.perf_counter_ns() - t
            assert p == expect
            return ns

        jobs = {"Yuami": [folder / "yu", src, out],
                "R": ["Rscript", "--vanilla", D / "sum.R", *args],
                "V8": ["node", D / "sum.js", *args],
                "OCaml": [folder / "ml", *args], "Rust": [folder / "rs", *args],
                "C": [folder / "c", *args]}
        with ExitStack() as stack:
            children = {n: worker(stack, argv) for n, argv in jobs.items()}
            rng = random.Random(20261229)
            for base in range(-WARM, RUNS, len(NAMES)):
                order = NAMES.copy()
                rng.shuffle(order)
                for i in range(len(order)):
                    for j, name in enumerate(order[i:] + order[:i]):
                        ns = numpy() if name == "NumPy" else compare.observe(children[name], 0, 1)
                        assert ns > 0
                        writer.writerow([task, base + i, j, name, ns])
                sys.stdout.flush()
            for p in children.values():
                p.stdin.close()
                assert p.wait() == 0


def report(file):
    with file.open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == (RUNS + WARM) * len(NAMES) * len(CASES)
    for task in CASES:
        for n in NAMES:
            rows = [r for r in data if r["case"] == task and r["name"] == n and int(r["block"]) >= 0]
            assert [int(r["block"]) for r in rows] == list(range(RUNS))
            positions = [int(r["position"]) for r in rows]
            assert all(positions.count(i) == RUNS // len(NAMES) for i in range(len(NAMES)))
            values = [int(r["ns"]) / 1e6 for r in rows]
            q = statistics.quantiles(values, method="inclusive")
            print(f"{task:12} {n:8} {q[1]:.4f} ({q[0]:.4f}–{q[2]:.4f}) [{min(values):.4f}–{max(values):.4f}]")


if __name__ == "__main__":
    arg = Path(sys.argv[1])
    if arg.is_file():
        report(arg)
    else:
        with TemporaryDirectory() as tmp:
            run(Path(tmp), arg.resolve())
