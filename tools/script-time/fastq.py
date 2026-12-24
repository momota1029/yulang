#!/usr/bin/env python3
"""Compare FASTQ validation and folding on a fixed, artificial text file."""

import argparse
import json
import os
from pathlib import Path
from random import Random
from statistics import median
import sys
import tempfile

import compare
import pipeline


def setup(folder):
    rng = Random(42)
    with (folder / "input.fq").open("x", newline="\n", encoding="ascii") as out:
        for i in range(4096):
            text = "".join(rng.choices("N.", k=151))
            scores = "".join(chr(rng.randrange(33, 127)) for _ in range(151))
            out.write(f"@r{i}\n{text}\n+\n{scores}\n")
    (folder / "expected.txt").write_bytes(b"(4096, 618496)\n")
    (folder / "count.yu").write_text("""use std::bioc::fastq::*
my path = std::text::path::of_bytes: std::text::str::to_bytes "input.fq"
my add_size (n,total) i (r:fastq_record) = (n+1,total+r.sequence.len)
say: (fastq_file path).fold_fastq (0,0) add_size
""", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    with tempfile.TemporaryDirectory(prefix="yu-fastq-time-") as tmp:
        folder = Path(tmp).resolve()
        setup(folder)
        workers = {}
        for key in ("baseline", "candidate"):
            workers[key] = folder / key
            compare.compile_worker(getattr(args, key), workers[key], "pipeline.rs", externs=["mimalloc"])
        previous = Path.cwd()
        try:
            os.chdir(folder)
            records = compare.collect(workers, args.cpu, ["count.yu"], 1, ["count.yu", "expected.txt"],
                                      pairs=3, measure=pipeline.observe, peak_rss=True)
        finally:
            os.chdir(previous)
    for row in records:
        print(json.dumps(row))
    pipeline.summarize(records)
    for key in workers:
        peaks = [r["peak_kib"] for r in records if r["sample"] and r["build"] == key]
        print(key, "peak KiB", min(peaks), median(peaks), max(peaks), file=sys.stderr)


if __name__ == "__main__":
    main()
