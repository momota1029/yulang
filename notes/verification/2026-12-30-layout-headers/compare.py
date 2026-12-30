"""Run from the repository root. Pass CPU, baseline probe, candidate probe."""
import contextlib
import csv
import os
from pathlib import Path
import runpy
import statistics
import subprocess
import sys
import tempfile
import time


def inputs(root):
    pages = runpy.run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")
    pages["sources"](root)
    header = "use std::bioc::missing::*\n"
    loop = """my $p:list any=[..(1..3),(4,5),true]
for i in 0..2: &p[i] = $p[i+1]
$p
&p=[]
$p
&p=[(1,2),3]
&p=[.. $p,6]
$p
"""
    cases = {
        "mixed": header + loop,
        "missing": header + "say 1\n",
        "scalar": header + "my $sum=0\nfor i in 0..2: &sum = $sum + i\nsay $sum\n",
        "pcatools": Path("examples/bioc/pcatools.yu").read_text(),
        "paper": (root / "paper/article.yu").read_text(),
        "run": header + loop + "say: $p\n",
    }
    for name, text in cases.items():
        (root / f"{name}.yu").write_text(text)
    return list(cases)


def sample(child, mode, path):
    print(mode, path, file=child.stdin, flush=True)
    ns, output = child.stdout.readline().split(" ", 1)
    return int(ns), output


def compare(root):
    cases = inputs(root)
    cpu, baseline, candidate = sys.argv[1:]
    with contextlib.ExitStack() as children:
        processes = []
        start = time.monotonic()
        for exe in (baseline, candidate):
            proc = children.enter_context(subprocess.Popen(
                ["taskset", "-c", cpu, exe], env=dict(os.environ, YUAMI_CACHE="off"),
                text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE))
            processes.append(proc)
            assert proc.stdout.readline().strip() == "ready"
        log = csv.writer(sys.stdout, lineterminator="\n")
        log.writerow(["case", "bytes", "round", "base_ns", "candidate_ns"])
        for i in range(4):
            for j, name in enumerate(cases):
                path = root / f"{name}.yu"
                mode = "prepare" if name == "run" else "inspect"
                order = [0, 1] if (i + j) % 2 == 0 else [1, 0]
                pair = {k: sample(processes[k], mode, path) for k in order}
                if pair[0][1] != pair[1][1]:
                    raise ValueError(f"different outcomes for {name}")
                log.writerow([name, path.stat().st_size, i, pair[0][0], pair[1][0]])
        for child in processes:
            status = Path(f"/proc/{child.pid}/status").read_text().splitlines()
            print(next(s for s in status if s.startswith("VmHWM:")), file=sys.stderr)
            child.stdin.close()
            assert child.wait() == 0
        print("seconds", time.monotonic() - start, file=sys.stderr)


def summary(path):
    with open(path) as stream:
        rows = [row for row in csv.DictReader(stream) if row["round"] != "0"]
    for name in dict.fromkeys(row["case"] for row in rows):
        group = [row for row in rows if row["case"] == name]
        a, b = [[int(row[key]) / 1e6 for row in group] for key in ("base_ns", "candidate_ns")]
        print(name, *("%.2f [%.2f, %.2f]" % (statistics.median(z), min(z), max(z))
                      for z in (a, b, [100 * (y / x - 1) for x, y in zip(a, b)])))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        summary(sys.argv[1])
    else:
        with tempfile.TemporaryDirectory() as directory:
            compare(Path(directory))
