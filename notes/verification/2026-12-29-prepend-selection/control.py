"""Repeat typed inputs with an alternating order, including unsupported rationals."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-prefix-types"))
from typed import annotated, run, report

if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as folder:
            run(Path(folder), list(map(Path, sys.argv[1:3])),
                ["rational-front", "rational", "front", "append", "spread"], annotated, samples=64)
