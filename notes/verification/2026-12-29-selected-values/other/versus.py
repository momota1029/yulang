"""Compare checked, warmed workers on one prepared 200k-row filter."""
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
NAMES = ["Yuami", "NumPy", "R", "V8-filter", "V8-loop", "OCaml", "Rust", "C"]
WARM, RUNS = 8, 64


def run(folder, lib):
    os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      YUAMI_CACHE="off", YULANG_CACHE="off")
    sys.path.insert(0, str(D.parent))
    sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
    import numpy as np
    import compare
    from languages import worker
    from pair import prepare

    src, out = prepare(folder, "value")
    compare.compile_worker(lib, folder / "yu", "invocations.rs", externs=("mimalloc",),
                           cfgs=("prepared_columns",))
    shutil.copy(D / "select.ml", folder)
    for cmd in (["cc", "-O3", "-std=c11", D / "select.c", "-o", "c"],
                ["rustc", "-O", "--edition=2024", D / "select.rs", "-o", "rs"],
                ["ocamlopt", "-O3", "unix.cmxa", "select.ml", "-o", "ml"]):
        subprocess.run(cmd, cwd=folder, check=True)

    os.sched_setaffinity(0, {8})
    x = 0.25 * ((7919*np.arange(200_000)) % 16381) - 1024.0

    def numpy():
        t = time.perf_counter_ns()
        p = x[x > 750.0]
        ns = time.perf_counter_ns() - t
        assert (len(p), *p[:3], p[len(p)//2], p[-1]) == (113350, 955.75, 2935.5, 820, 1400.5, 1845.25)
        return ns

    jobs = {"Yuami": [folder / "yu", src, out],
            "R": ["Rscript", "--vanilla", D / "select.R"],
            "V8-filter": ["node", D / "select.js", "filter"],
            "V8-loop": ["node", D / "select.js", "loop"],
            "OCaml": [folder / "ml"], "Rust": [folder / "rs"], "C": [folder / "c"]}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["block", "position", "name", "ns"])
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
                    writer.writerow([base + i, j, name, ns])
            sys.stdout.flush()
        for p in children.values():
            p.stdin.close()
            assert p.wait() == 0


def report(file):
    with file.open() as f:
        data = list(csv.DictReader(f))
    assert len(data) == (RUNS + WARM) * len(NAMES)
    for n in NAMES:
        rows = [r for r in data if r["name"] == n and int(r["block"]) >= 0]
        assert [int(r["block"]) for r in rows] == list(range(RUNS))
        positions = [int(r["position"]) for r in rows]
        assert all(positions.count(i) == RUNS // len(NAMES) for i in range(len(NAMES)))
        values = [int(r["ns"]) / 1e6 for r in rows]
        q = statistics.quantiles(values, method="inclusive")
        print(f"{n:12} {q[1]:.4f} ({q[0]:.4f}–{q[2]:.4f}) [{min(values):.4f}–{max(values):.4f}]")


if __name__ == "__main__":
    arg = Path(sys.argv[1])
    if arg.is_file():
        report(arg)
    else:
        with TemporaryDirectory() as tmp:
            run(Path(tmp), arg.resolve())
