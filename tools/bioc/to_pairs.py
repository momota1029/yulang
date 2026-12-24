#!/usr/bin/env python3
"""Validate a local .pairs or .pairs.gz contact table and write an uncompressed copy."""

from pathlib import Path
import sys

from atomic_output import run_converter

PROGRAM = Path(__file__).resolve().parents[2] / "examples/bioc/pairs/to_pairs.yu"


if __name__ == "__main__":
    sys.exit(run_converter(PROGRAM, __doc__, "new .pairs file"))
