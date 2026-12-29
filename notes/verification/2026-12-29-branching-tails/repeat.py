"""One longer run for the short calls and sensitive controls."""
import os
from pathlib import Path
from runpy import run_path
import sys
from tempfile import TemporaryDirectory

from sizes import balance, prepare

base = Path(__file__).resolve().parent.parent / "2026-12-29-word-counts"
examples = run_path(str(base / "pairs.py"))
controls = ["fib", "queens", "tak", "trees"]
numeric = ["collatz-16", "collatz-256", "mandel-8", "collatz-3000", "mandel-64"]


def input_files(folder, key, mode):
    if key in controls:
        return examples["inputs"](folder, key, mode)
    return prepare(folder, key, mode)


if __name__ == "__main__":
    balance.COUNT = 48
    if len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            examples["prepare"](Path(os.environ["EXAMPLES"]), folder, controls)
            balance.measure(folder, list(map(Path, sys.argv[1:3])),
                            [("all", k) for k in controls + numeric], input_files)
