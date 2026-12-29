"""Report individual stages only from the instrumented build. Verify every PDF."""
from collections import defaultdict
import csv
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys


def run(folder, binary, passes):
    os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
    cases = ["short", "paper", "math", "long"]
    rng = random.Random(2309)
    for k in range(passes+1):
        rng.shuffle(cases)
        for name in cases:
            p = folder / name
            pdf = p/"staged.pdf"
            pdf.unlink(missing_ok=True)
            proc = subprocess.run([binary, "article.yu", "-o", pdf], cwd=p,
                                  timeout=175, text=True, stderr=subprocess.PIPE)
            if proc.returncode:
                raise ValueError(proc.stderr[:1700])
            if pdf.read_bytes() != (p/"Yuami-default.pdf").read_bytes():
                raise ValueError(name + " changed output")
            row = {"case": name, "trial": k}
            for line in proc.stderr.splitlines():
                if line.startswith("stage_ns "):
                    _, label, ns = line.split()
                    if label in row:
                        raise ValueError("more than one compilation")
                    row[label] = int(ns)
            if k == 0 and name == cases[0]:
                out = csv.DictWriter(sys.stdout, list(row), lineterminator="\n")
                out.writeheader()
            out.writerow(row)
            sys.stdout.flush()


def summarize(path):
    groups = defaultdict(list)
    with path.open() as f:
        reader = csv.DictReader(f)
        for row in reader:
            if int(row["trial"]):
                groups[row["case"]].append(row)
    print("stages", *groups)
    for key in reader.fieldnames[2:]:
        print(key, *(round(statistics.median(int(row[key]) for row in xs)/1e6, 3)
                     for xs in groups.values()))


if __name__ == "__main__":
    if len(sys.argv) == 2:
        summarize(Path(sys.argv[1]))
    else:
        run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]))
