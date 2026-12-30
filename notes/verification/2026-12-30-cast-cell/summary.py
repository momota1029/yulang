"""Check exact equality within each workload, then summarize independent processes."""
import csv
from pathlib import Path
from statistics import median
import sys


def report(directory, jit):
    table = csv.writer(sys.stdout, lineterminator="\n")
    table.writerow(["case", "n", "engine", "count", "median_ms", "min_ms", "max_ms"])
    for key, sizes in [("w3_float_calc", [1000, 1000, 4000, 16000]),
                       ("fx_orig", [50, 100, 200])]:
        agreed = None
        for name in ["before", "after", "jit"]:
            folder = jit if name == "jit" else directory
            lead = "" if name == "jit" else f"{name}-"
            times = []
            for path in sorted(folder.glob(f"{lead}[0-9]*-{key}.out")):
                lines = path.read_text().splitlines()
                answers = lines[::2]
                if agreed is None:
                    agreed = answers
                assert agreed == answers and len(lines) == 2 * len(sizes), path
                times.append([int(t)/1e6 for t in lines[1::2]])
            assert times
            for i, n in enumerate(sizes):
                if key == "w3_float_calc" and i == 0:
                    continue
                xs = [tt[i] for tt in times]
                table.writerow([key, n, name, len(xs),
                                *[f"{stat(xs):.6f}" for stat in (median, min, max)]])


if __name__ == "__main__":
    report(*map(Path, sys.argv[1:]))
