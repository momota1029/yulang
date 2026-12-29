"""Put an independent ambient operation around each call, keeping its answer."""
import csv
import os
from pathlib import Path
import random
import runpy
from statistics import median
import sys

D = Path(__file__).resolve().parent.parent
cases = runpy.run_path(str(D / "2026-12-29-state-induction/advance.py"))
clock = runpy.run_path(str(D / "2026-12-29-word-counts/compare.py"))
WARM, KEEP = clock["WARM"], clock["KEEP"]
INPUTS = ("state-1", "state-256", "state-100000", "read-100000", "up-200000",
          "down-200000", "early-50000", "ticks-200000", "swap-4096",
          "stack-4096", "wide-256", "fork-10", "outer-8")


def prepare(folder, key):
    name, size = key.split("-")
    body, expr, expected = cases["source"](name, int(size))
    src = folder / f"{key}.yu"
    src.write_text("use std::time::*\n" + clock["program"](body, expr, WARM + KEEP))
    return src, expected


def check(folder):
    body = (Path(os.environ["EXAMPLES"]) / "yu/state.yu").read_text()
    code = (folder / "state-100000.yu").read_text()
    if not code.startswith(body):
        raise ValueError("state example does not match")


def report(path):
    values = {}
    with path.open() as f:
        for r in csv.DictReader(f):
            i = int(r["iteration"])
            if i >= WARM:
                values.setdefault((r["input"], r["binary"]), []).append(int(r["ns"]))
    for key in INPUTS:
        a, b = (values[(key, version)] for version in ("before", "after"))
        if len(a) != 3*KEEP or len(b) != 3*KEEP:
            raise ValueError(key)
        ms = lambda t: f"{median(t)/1e6:.6f} ({min(t)/1e6:.6f}–{max(t)/1e6:.6f})"
        print(f"{key}  {ms(a)} → {ms(b)}")


def run(folder, before, after):
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    folder.mkdir(exist_ok=True)
    prepared = {key: prepare(folder, key) for key in INPUTS}
    check(folder)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["pass", "input", "binary", "iteration", "ns"])
    rng = random.Random(20261229)
    for p in range(3):
        order = list(prepared)
        rng.shuffle(order)
        for i, key in enumerate(order):
            pair = [("before", before), ("after", after)]
            if (i + p) % 2:
                pair.reverse()
            for label, exe in pair:
                times = clock["run"](exe, *prepared[key])
                out.writerows((p, key, label, j, ns) for j, ns in enumerate(times))
                sys.stdout.flush()


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        run(*map(Path, sys.argv[1:4]))
