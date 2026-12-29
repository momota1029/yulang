"""Rotate seven implementations on prepared arrays, with a checked fresh result."""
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
CASES = ("difference", "ends", "identity")
N = 200000
POS = (0, 1, 1020, N//2, N-1)


def run(folder, lib):
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      YUAMI_CACHE="off", YULANG_CACHE="off")
    sys.path.insert(0, str(D.parent / "2026-12-29-offset-reads"))
    sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
    import numpy as np
    import compare
    from languages import worker
    from windows import prepare

    compare.compile_worker(lib, folder / "yu", "invocations.rs", externs=("mimalloc",),
                           cfgs=("prepared_columns",))
    shutil.copy(D / "read.ml", folder)
    for cmd in (["cc", "-O3", "-march=native", "-std=c11", D / "read.c", "-o", "c"],
                ["rustc", "-O", "-C", "target-cpu=native", "--edition=2024", D / "read.rs", "-o", "rs"],
                ["ocamlopt", "-O3", "unix.cmxa", "read.ml", "-o", "ml"]):
        subprocess.run(cmd, cwd=folder, check=True)

    os.sched_setaffinity(0, {8})
    x = 0.25 * (np.arange(N+3) % 1021) - 112.0
    ids = (131071*np.arange(N)) % N
    tasks = [lambda: x[1:N+1] - x[:N], lambda: x[:N] - x[N-1::-1], lambda: x[ids]]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "block", "position", "name", "ns"])
    for op, task in enumerate(CASES):
        def v(i):
            return 0.25*(i%1021)-112.0
        expect = [(v(i+1)-v(i), v(i)-v(N-1-i), v(i*131071%N))[op] for i in POS]
        args = list(map(str, (op, *expect)))
        src, out = prepare(folder, task, "prepared")
        src.write_text(src.read_text().split("say (builtin::length")[0] +
                       "say (builtin::length p," + ",".join(f"p[{k}]" for k in POS) + ")\n")
        out.write_text(f"0\n1\n{(N, *expect)}\n")
        numpy_fn = tasks[op]

        def numpy():
            t = time.perf_counter_ns()
            p = numpy_fn()
            ns = time.perf_counter_ns() - t
            assert p.shape == (N,) and [p[i] for i in POS] == expect
            return ns

        jobs = {"Yuami": [folder / "yu", src, out],
                "R": ["Rscript", "--vanilla", D / "read.R", *args],
                "V8": ["node", D / "read.js", *args],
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
