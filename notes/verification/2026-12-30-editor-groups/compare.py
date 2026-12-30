"""Run from the repository root. Pass CPU, baseline probe, candidate probe."""
import contextlib
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def inputs():
    header = "use std::bioc::missing::*\n"
    return {
        "expression": header + "say #\n",
        "function": header + "my bump x=x+#\nsay: bump 5\n",
        "recursive": header + "my f x = g x\nmy g x = if x == 0: # else: f (x-1)\nsay: f 5\n",
        "stats": "use std::stats::*\nmy f n = mean [1,n,#]\nsay: f 3\n",
        "pcatools": Path("examples/bioc/pcatools.yu").read_text().replace(
            "threshold=0.1", "threshold=0.#"),
    }


def sample(child, mode, path):
    print(mode, path, file=child.stdin, flush=True)
    ns, output = child.stdout.readline().split(" ", 1)
    return int(ns), output


def compare(root):
    cases = inputs()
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
        for j, (name, text) in enumerate(cases.items()):
            path = root / f"{name}.yu"
            assert text.count("#") == 1
            for i in range(4):
                path.write_text(text.replace("#", str(i+1)))
                mode = str(i)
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
