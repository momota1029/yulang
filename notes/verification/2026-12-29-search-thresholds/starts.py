"""Measure a full first invocation or the second one within the same machine."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory

import trial

balance = trial.gen["balance"]


def prepare(root, key, mode):
    return trial.source(root, key, mode == "warm")


if __name__ == "__main__":
    balance.COUNT = int(sys.argv[1])
    if balance.COUNT < 4 or balance.COUNT % 4:
        raise ValueError("expected a positive multiple of four")
    if len(sys.argv) == 3:
        balance.report(Path(sys.argv[2]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                            [(mode, key) for key in sys.argv[5:]
                             for mode in sys.argv[4].split(",")], prepare)
