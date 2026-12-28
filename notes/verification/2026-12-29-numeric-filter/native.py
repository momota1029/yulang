"""Rotate four checked workers on one CPU. A round contains every order position."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
OTHER = D.parent / "2026-12-29-selected-values" / "other"
sys.path.insert(0, str(OTHER.parent))
sys.path.insert(0, str(D.parent / "2026-12-28-paths-time"))
sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
import compare
from languages import worker
from pair import prepare
from summary import describe

NAMES = ["Yuami", "C", "Rust", "AVX2"]
WARM, RUNS = 8, 128


def run(folder, lib):
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    src, out = prepare(folder, "value")
    compare.compile_worker(lib, folder / "Yuami", "invocations.rs", externs=("mimalloc",),
                           cfgs=("prepared_columns",))
    for name, source in [("C", OTHER), ("AVX2", D)]:
        subprocess.run(["cc", "-std=c11", "-O3", "-march=native", source / "select.c",
                        "-o", folder / name], check=True)
    subprocess.run(["rustc", "-O", "-Ctarget-cpu=native", "--edition=2024",
                    OTHER / "select.rs", "-o", folder / "Rust"], check=True)
    os.sched_setaffinity(0, {8})
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["block", "position", "name", "ns"])
    with ExitStack() as stack:
        children = {n: worker(stack, [folder / n] + ([src, out] if n == "Yuami" else []))
                    for n in NAMES}
        rng = random.Random(20261229)
        for base in range(-WARM, RUNS, 4):
            order = NAMES.copy()
            rng.shuffle(order)
            for i in range(4):
                for j, name in enumerate(order[i:] + order[:i]):
                    ns = compare.observe(children[name], 0, 1)
                    assert ns > 0
                    writer.writerow([base + i, j, name, ns])
        for p in children.values():
            p.stdin.close()
            assert p.wait() == 0


def report(file):
    with file.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == (WARM + RUNS) * len(NAMES)
    values = {}
    for name in NAMES:
        data = [r for r in rows if r["name"] == name and int(r["block"]) >= 0]
        assert [int(r["block"]) for r in data] == list(range(RUNS))
        positions = [int(r["position"]) for r in data]
        assert all(positions.count(i) == RUNS // 4 for i in range(4))
        values[name] = [int(r["ns"])/1e6 for r in data]
    for name in NAMES[1:]:
        describe(name, values[name], values["Yuami"], 4)


if __name__ == "__main__":
    arg = Path(sys.argv[1])
    if arg.is_file():
        report(arg)
    else:
        with TemporaryDirectory() as tmp:
            run(Path(tmp), arg.resolve())
