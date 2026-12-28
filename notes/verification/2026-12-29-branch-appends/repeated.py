"""Measure the controls with more pairs after an inconclusive three samples."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
import arms

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
from balance import measure, report
from probe import write


def prepare(folder, name, mode):
    if name == "short":
        return write(folder, "pick", 257)
    return arms.write(folder, name)


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        names = ["first", "reversed", "text", "text-reversed", "direct", "short"]
        with TemporaryDirectory() as tmp:
            measure(Path(tmp), list(map(Path, sys.argv[1:3])), [("all", n) for n in names], prepare)
