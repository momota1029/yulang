"""Check whole output vectors outside the measured interval."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
import balance
import ordering


def prepare(folder, key, mode):
    case, n = key.split("-")
    return ordering.prepare(folder, case, mode, int(n))


if __name__ == "__main__":
    balance.COUNT = int(sys.argv[1])
    if len(sys.argv) == 3:
        balance.report(Path(sys.argv[2]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                            [("prepared", case) for case in sys.argv[4:]], prepare)
