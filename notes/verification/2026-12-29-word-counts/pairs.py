"""Alternate the two register workers on clock-free copies of the examples."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance
from runpy import run_path
examples = run_path(str(D / "compare.py"))
ANSWERS, prepare = examples["ANSWERS"], examples["prepare"]


def inputs(folder, name, mode):
    return folder / f"pure-{name}.yu", folder / f"pure-{name}.out"


if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1:2] == ["--blocks"]:
        balance.COUNT = int(sys.argv[2])
        if balance.COUNT < 4 or balance.COUNT % 4:
            raise ValueError("expected a positive multiple of four")
        del sys.argv[1:3]
    if len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        source, a, b = map(Path, sys.argv[1:4])
        names = sys.argv[4:] or [name for name in ANSWERS if name != "words"]
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            prepare(source, folder, names)
            balance.measure(folder, [a, b], [("all", n) for n in names], inputs)
