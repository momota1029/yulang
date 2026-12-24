"""Combine the four JSONL runs in verification.md, keeping the warm-up separate."""
from collections import defaultdict
import csv
import json
from pathlib import Path
from statistics import quantiles
import sys


def collect(directory):
    samples = defaultdict(list)
    cpus = set()
    for group in ("prepared", "full", "start", "launch"):
        phases = ("prepare", "total", "wall", "off", "first", "hit") if group == "start" else ("elapsed",)
        with (directory / f"{group}.jsonl").open(encoding="utf-8") as stream:
            for line in stream:
                row = json.loads(line)
                cpus.add(row["cpu"])
                if group in ("prepared", "full") and row["prepared"] != (group == "prepared"):
                    raise ValueError(f"column preparation mismatch in {group}")
                for phase in phases:
                    key = group, row["case"], row["build"], phase
                    ns = row["ns"] if phase == "elapsed" else round(row[phase] * 1e6)
                    if ns <= 0 or row["sample"] != len(samples[key]):
                        raise ValueError((key, ns, row["sample"]))
                    samples[key].append(ns)
    if len(cpus) != 1 or len(samples) != 2 * 12 * 7 + 3 * 2 * 6 + 10:
        raise ValueError((cpus, len(samples)))
    return samples


def write(samples, stream):
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["group", "case", "build", "phase", "pairs", "min_ms", "q1_ms",
                     "median_ms", "q3_ms", "max_ms", "warmup_ns",
                     *(f"pair{i:02}_ns" for i in range(1, 16))])
    for key, values in samples.items():
        warmup, *measured = values
        n = len(measured)
        if n != (5 if key[0] == "launch" else 15):
            raise ValueError((key, n))
        quartiles = quantiles(measured, n=4, method="inclusive")
        summary = (min(measured), *quartiles, max(measured))
        writer.writerow([*key, n, *(f"{v/1e6:.6f}" for v in summary),
                         warmup, *measured, *([""] * (15 - n))])


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: samples.py DIRECTORY")
    write(collect(Path(sys.argv[1])), sys.stdout)
