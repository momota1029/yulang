#!/usr/bin/env python3
"""Convert a local FASTQ, gzipped FASTQ or SRA file to a new, uncompressed FASTQ."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

from atomic_output import output_file

PROGRAM = Path(__file__).resolve().parents[2] / "examples/bioc/fastq/to_fastq.yu"


def convert(cli, source, destination):
    if not source.is_file():
        raise ValueError(f"expected a regular local file at {source}")
    # Keep the supplied extension even when it is the name of a symlink.
    command = [cli, "run", PROGRAM, "--", source.absolute()]
    with output_file(destination) as staged:
        with staged.open("xb") as out:
            subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out, check=True)
            out.flush()
            os.fsync(out.fileno())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path, help="new FASTQ file")
    parser.add_argument("--cli", default="yulang", help="Yulang executable")
    args = parser.parse_args()
    try:
        convert(args.cli, args.source, args.destination)
    except subprocess.CalledProcessError as exc:
        return exc.returncode if exc.returncode > 0 else 1
    except (OSError, ValueError) as exc:
        print(f"to_fastq: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
