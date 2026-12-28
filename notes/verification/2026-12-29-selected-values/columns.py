"""Compare calls on identical input columns with different payloads."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
from balance import measure, report
from pair import FORMS, prepare


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            tasks = [("prepared", t) for t in (sys.argv[3:] or FORMS)]
            measure(Path(tmp), list(map(Path, sys.argv[1:3])), tasks, prepare)
