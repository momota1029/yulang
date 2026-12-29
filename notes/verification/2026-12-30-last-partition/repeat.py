"""Check uncertain changes in the two directions of process assignment."""
from pathlib import Path
import os
import runpy
import sys
from tempfile import TemporaryDirectory

v = Path(__file__).resolve().parent.parent
levels = runpy.run_path(str(v / "2026-12-29-partition-readers/levels.py"))
balance = levels["other"]["probe"].balance
balance.COUNT = 64

if __name__ == "__main__":
    if len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", key) for key in sys.argv[3:]], levels["task"])
