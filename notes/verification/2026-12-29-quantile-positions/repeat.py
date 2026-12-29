"""Repeat the high variance inputs and inspect the upper request threshold."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

driver = runpy.run_path(str(Path(__file__).with_name("positions.py")))
balance = driver["other"]["probe"].balance
balance.COUNT = 48

if __name__ == "__main__":
    if len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", k) for k in sys.argv[3:]], driver["task"])
