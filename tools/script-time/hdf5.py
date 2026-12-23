#!/usr/bin/env python3
"""Compare two native readers on a fixed-size HDF5 block copy in a temporary directory."""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import sys
import tempfile

import h5py
import numpy as np

import compare
import pipeline


def setup(folder):
    n, p, height = 4096, 1024, 512
    with h5py.File(folder / "values.h5", "x") as handle:
        data = handle.create_dataset("matrix", shape=(n, p), dtype="f8", chunks=(64, p))
        for i in range(0, n, 64):
            data[i:i+64] = np.arange(i*p, (i+64)*p, dtype="f8").reshape(64, p)
    total = sum(i*p + (i+height)*p - 1 for i in range(0, n, height))
    (folder / "expected.txt").write_text(f"({total}.0, {n*p-1}.0)\n", encoding="utf-8")
    program = f"""use std::bioc::hdf5::*
my path name = std::text::path::of_bytes: std::text::str::to_bytes name
my source = open_h5(path "values.h5")
my target = create_h5(path "staging.h5",source.h5_row_ids 0 source.rows,source.h5_col_ids 0 source.cols)
my copy s i (block:h5_block) =
    target.write_h5_rows i block
    my n = builtin::length block.values
    s+block.values[0]+block.values[n-1]
my sum = source.fold_h5_blocks {height} 0.0 copy
source.close_h5
my last = target.read_h5_block (target.rows-1) target.rows (target.cols-1) target.cols
target.close_h5
say: (sum,last.values[0])
"""
    (folder / "copy.yu").write_text(program, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    with tempfile.TemporaryDirectory(prefix="yu-hdf5-copy-") as tmp:
        folder = Path(tmp).resolve()
        setup(folder)
        workers = {}
        for key in ("baseline", "candidate"):
            workers[key] = folder / key
            compare.compile_worker(getattr(args, key), workers[key], "pipeline.rs", externs=["mimalloc"])
        # The script opens only relative paths. Every run closes its
        # staging table without publishing, ready for the other worker.
        previous = Path.cwd()
        try:
            os.chdir(folder)
            records = compare.collect(workers, args.cpu, ["copy.yu"], 1, ["copy.yu", "expected.txt"],
                                      pairs=3, measure=pipeline.observe, peak_rss=True)
            if Path("staging.h5").exists():
                raise RuntimeError("unsaved output was published")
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
