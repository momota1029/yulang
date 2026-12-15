"""Measure the cost of projecting fields with many distinct nominal owners."""

import csv
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def main(before, after):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["owners", "round", "before_ns", "after_ns"])
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "owners.yu"
        for size in [128, 512, 2048, 4096]:
            path.write_text(
                "".join(f"struct item{i} {{ v:list int }}\n" for i in range(size))
                + "".join(f"our id{i} (x: item{i}) = x.v\n" for i in range(size))
            )
            expected = "".join(
                f"id{i}: item{i} -> list int\n" for i in range(size)
            ).encode()
            for iteration in range(8):
                pair = [before, after]
                if iteration % 2:
                    pair.reverse()
                timings = {}
                for cli in pair:
                    start = time.monotonic_ns()
                    out = subprocess.check_output([cli, "check", "--types", path])
                    timings[cli] = time.monotonic_ns() - start
                    if out != expected:
                        raise ValueError(f"unexpected public types: {cli}, {size}")
                if iteration:
                    writer.writerow([size, iteration, timings[before], timings[after]])


if __name__ == "__main__":
    main(*sys.argv[1:])
