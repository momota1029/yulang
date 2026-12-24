#!/usr/bin/env python3
"""Convert a local FASTQ, gzipped FASTQ or SRA file to a new, uncompressed FASTQ."""

from pathlib import Path
import sys

from atomic_output import run_converter

PROGRAM = Path(__file__).resolve().parents[2] / "examples/bioc/fastq/to_fastq.yu"


if __name__ == "__main__":
    sys.exit(run_converter(PROGRAM, __doc__, "new FASTQ file"))
