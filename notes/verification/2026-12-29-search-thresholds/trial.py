"""Explore backend choices with identically instrumented private builds."""
from contextlib import ExitStack
import csv
import os
from pathlib import Path
import random
import runpy
from statistics import median
import sys
from tempfile import TemporaryDirectory

folder = Path(__file__).resolve().parent
gen = runpy.run_path(str(folder.parent / "2026-12-29-prepend-frames/branch.py"))
sys.path.insert(0, str(Path.cwd() / "tools/script-time"))
import compare
from languages import worker


def source(root, key, warm):
    src, answer = gen["prepare"](root, key, "all")
    if warm:
        body, _, call = src.read_text().rpartition("say: ")
        src.write_text(body + f"my first = {call}say 0\nmy second = {call}say 1\nsay first\nsay second\n")
        answer.write_text("0\n1\n" + answer.read_text()*2)
    return src, answer


def measure(lib, configs, iterations, tasks, root):
    if iterations < 2 or iterations % 2:
        raise ValueError("expected even iterations")
    progs = {}
    for warm in [False, True]:
        progs[warm] = root / f"worker-{warm}"
        compare.compile_worker(lib, progs[warm], "invocations.rs", externs=("mimalloc",),
                               cfgs=("prepared_columns",) if warm else ())
    os.sched_setaffinity(0, {8})
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["task", "round", "slot", "option", "ns"])
    for task in tasks:
        warm = task.startswith("warm-")
        src, answer = source(root, task.removeprefix("warm-"), warm)
        rng = random.Random(20261229)
        with ExitStack() as stack:
            procs = {}
            for opt in configs:
                mode, count, stride = opt.split(".")
                os.environ.update(YU_JIT=mode, YU_WARM=count, YU_STRIDE=stride)
                procs[opt] = worker(stack, [progs[warm], src, answer])
            for i in range(-2, iterations, 2):
                order = rng.sample(configs, len(configs))
                for back, group in enumerate((order, order[::-1])):
                    for j, opt in enumerate(group):
                        value = compare.observe(procs[opt], 0, 1)
                        if value <= 0:
                            raise ValueError(value)
                        out.writerow([task, i+back, j, opt, value])
            for proc in procs.values():
                proc.stdin.close()
                if proc.wait():
                    raise RuntimeError("invalid result")
        sys.stdout.flush()


def report(src):
    with src.open() as f:
        data = list(csv.DictReader(f))
    options = list(dict.fromkeys(row["option"] for row in data))
    print("task", *options)
    for task in dict.fromkeys(row["task"] for row in data):
        samples = [row for row in data if row["task"] == task and int(row["round"]) >= 0]
        print(task, *(f'{median(int(r["ns"]) for r in samples if r["option"]==opt)/1e6:.4f}'
                      for opt in options))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            measure(Path(sys.argv[1]), sys.argv[2].split(","), int(sys.argv[3]),
                    sys.argv[4:], Path(tmp))
