"""Measure construction and all-row search for a two-coordinate reference."""
import argparse
import json
import os
from pathlib import Path
import random
import statistics
import sys
import tempfile

from compare import collect, compile_worker


def inputs():
    rng = random.Random(20261224)
    x = [[rng.random(), rng.random()] for _ in range(512)]
    expected = []
    for i, (a, b) in enumerate(x):
        pairs = sorted(((a-c)**2 + (b-d)**2, j)
                       for j, (c, d) in enumerate(x) if i != j)
        expected.append([j for _, j in pairs[:8]])
    return x, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--previous", type=Path,
                        help="also run a previous neighbors.yu using the same VM")
    args = parser.parse_args()
    os.environ["YULANG_CACHE"] = "off"
    x, ids = inputs()
    source = "use std::bioc::neighbors::*\n"
    variants = {}
    if args.previous:
        variants["previous"] = (args.previous.read_text(encoding="utf-8"), "build_index")
    variants["exhaustive"] = (source, "build_index")
    variants["tree"] = (source, "kd_index")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        binary = tmp / "invocations"
        compile_worker(args.release, binary, "invocations.rs", externs=["mimalloc"])
        expected = tmp / "expected"
        expected.write_text(json.dumps(ids) + "\n", encoding="utf-8")
        paths = {}
        for name, (definitions, method) in variants.items():
            path = tmp / f"{name}.yu"
            program = f"""{definitions}
my cloud:array (array float) = {json.dumps(x)}
my idx = cloud.{method}
say: (idx.find_knn 8).index
"""
            path.write_text(program, encoding="utf-8")
            paths[name] = [path, expected]
        records = collect(dict.fromkeys(paths, binary), args.cpu, ["knn"], 1, paths, pairs=3)
    for record in records:
        print(json.dumps(record))
    for name in variants:
        ms = [r["ns"] / 1e6 for r in records if r["sample"] and r["build"] == name]
        print(f"{name} {statistics.median(ms):.3f} ({min(ms):.3f}–{max(ms):.3f}) ms",
              file=sys.stderr)


if __name__ == "__main__":
    main()
