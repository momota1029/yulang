"""Run a private copy, preserve all rounds, check every answer."""
import argparse
import csv
import os
from pathlib import Path
from random import Random
from resource import getrusage, RUSAGE_CHILDREN
from runpy import run_path
import subprocess

base = Path(__file__).resolve().parent.parent / "2026-12-29-word-counts"
driver = run_path(str(base / "compare.py"))
ANSWERS = driver["ANSWERS"]
WARM, KEEP = driver["WARM"], driver["KEEP"]
YUAMI = ("before", "before-jit", "after", "after-jit")
OTHER = {
    "C": ["./b_c"],
    "OCaml": ["./b_ml"],
    "Node": ["node", "b.js"],
    "LuaJIT": ["luajit", "b.lua"],
    "Python": ["python3", "-B", "b.py"],
    "Ruby": ["ruby", "b.rb"],
}


def run(work, paths, name, runtime):
    if runtime in YUAMI:
        cmd = [paths[runtime], "run", "--depth", "65536", work / "timed" / f"{name}.yu"]
    else:
        cmd = [*OTHER[runtime], name, str(WARM + KEEP)]
    start = getrusage(RUSAGE_CHILDREN)
    result = subprocess.run(cmd, cwd=work, timeout=120, text=True, stdout=subprocess.PIPE,
                            check=True, env={**os.environ, "YUAMI_CACHE": "off", "YULANG_CACHE": "off"})
    end = getrusage(RUSAGE_CHILDREN)
    cpu = round((end.ru_utime - start.ru_utime + end.ru_stime - start.ru_stime) * 1e9)
    rows = list(map(int, result.stdout.split()))
    if (len(rows) != 2 * (WARM + KEEP) or rows[::2] != [ANSWERS[name]] * (WARM + KEEP)
            or min(rows[1::2]) < 0):
        raise ValueError((name, runtime, rows))
    return cpu, rows[1::2]


def schedule(names, participants, passes):
    seed = Random(20261229)
    names = list(names)
    for p in range(passes):
        seed.shuffle(names)
        for name in names:
            order = list(participants)
            seed.shuffle(order)
            for runtime in order:
                if name != "state" or runtime != "C":
                    yield p, name, runtime


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder", type=Path)
    ap.add_argument("csv", type=Path)
    ap.add_argument("binaries", nargs="*", type=Path)
    ap.add_argument("--check-tools", action="store_true",
                    help="check the six comparison programs on the full input set once")
    opt = ap.parse_args()
    work = opt.folder.resolve()
    if len(os.sched_getaffinity(0)) != 1:
        ap.error("use taskset to select one CPU")
    if opt.check_tools:
        if opt.binaries:
            ap.error("tool check takes no Yuami binaries")
        participants = list(OTHER)
    else:
        if len(opt.binaries) != 4:
            ap.error("supply both builds of each revision in the order " + ", ".join(YUAMI))
        participants = [*YUAMI, *OTHER]
    paths = {k: v.resolve(strict=True) for k, v in zip(YUAMI, opt.binaries)}
    driver["prepare"](work, work / "timed", ANSWERS)
    order = schedule(ANSWERS, participants, 1 if opt.check_tools else 3)
    with opt.csv.open("x") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(["pass", "input", "binary", "answer", "process_cpu_ns",
                         *(f"ns_{i}" for i in range(WARM + KEEP))])
        for i, (p, name, runtime) in enumerate(order, 1):
            cpu, times = run(work, paths, name, runtime)
            writer.writerow([p, name, runtime, ANSWERS[name], cpu, *times])
            file.flush()
            print(i, p, name, runtime, flush=True)


if __name__ == "__main__":
    main()
