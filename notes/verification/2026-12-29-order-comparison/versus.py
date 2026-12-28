"""Compare stable permutations. Every output index is checked after timing."""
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
NAMES = ["Yuami", "JIT", "NumPy", "R", "V8", "OCaml", "Rust", "C"]
WARM, RUNS = 8, 40
CASES = ("ties", "scattered", "sorted")
N = 65536


def prepare(folder, task):
    if task == "sorted":
        expr = "(builtin::int_div i 8)"
        keys = [i // 8 for i in range(N)]
    else:
        mod = {"ties": 1021, "scattered": 1048573}[task]
        expr = f"std::int::mod(i*i*313+17*i,{mod})"
        keys = [(i*i*313+17*i) % mod for i in range(N)]
    values = [(k-448)*0.25 for k in keys]
    ids = sorted(range(N), key=values.__getitem__)
    src, out = folder / "order.yu", folder / "order.out"
    src.write_text(rf"""use std::stats::*
my xs = (0..<{N}).map: \i -> ({expr}-448)*0.25
say 0
my p = order xs
say 1
say p
""")
    out.write_text(f"0\n1\n{ids}\n")
    inputs, expected = folder / "values", folder / "ids"
    inputs.write_text("".join(f"{v}\n" for v in values))
    expected.write_text("".join(f"{i}\n" for i in ids))
    return src, out, inputs, expected, values, ids


def run(folder, libs):
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      YUAMI_CACHE="off", YULANG_CACHE="off")
    sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
    import numpy as np
    import compare
    from languages import worker

    for lib, name in zip(libs, NAMES[:2], strict=True):
        compare.compile_worker(lib, folder / name, "invocations.rs", externs=("mimalloc",),
                               cfgs=("prepared_columns",))
    shutil.copy(D / "order.ml", folder)
    for cmd in (["cc", "-O3", "-march=native", "-std=c11", D / "order.c", "-o", "c"],
                ["rustc", "-O", "-C", "target-cpu=native", "--edition=2024", D / "order.rs", "-o", "rs"],
                ["ocamlopt", "-O3", "unix.cmxa", "order.ml", "-o", "ml"]):
        subprocess.run(cmd, cwd=folder, check=True)

    os.sched_setaffinity(0, {8})
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "block", "position", "name", "ns"])
    for task in CASES:
        src, out, inputs, expected, values, ids = prepare(folder, task)
        x, answer = np.array(values), np.array(ids)
        args = [inputs, expected]

        def numpy():
            t = time.perf_counter_ns()
            p = np.argsort(x, kind="stable")
            ns = time.perf_counter_ns() - t
            assert np.array_equal(p, answer)
            return ns

        jobs = {"Yuami": [folder / "Yuami", src, out], "JIT": [folder / "JIT", src, out],
                "R": ["Rscript", "--vanilla", D / "order.R", *args],
                "V8": ["node", D / "order.js", *args],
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
            run(Path(tmp), [arg.resolve(), Path(sys.argv[2]).resolve()])
