"""Read the length of the accumulator to keep a single value on the scalar path."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
from spread import balance, prepare as make

CASES = ("last", "first", "typed", "plus", "empty")


def prepare(folder, name, mode, n=2000):
    src, out = make(folder, name, mode, n)
    src.write_text(src.read_text().replace(
        "if std::int::mod", f"if builtin::length a < {2*n+5} and std::int::mod"))
    return src, out


if __name__ == "__main__":
    if sys.argv[1] in ("--full", "--inputs"):
        for case in sys.argv[4:] or CASES:
            prepare(Path(sys.argv[2]), case, "full" if sys.argv[1] == "--full" else "prepared", int(sys.argv[3]))
    else:
        balance.COUNT = int(sys.argv[1])
        if len(sys.argv) == 3:
            balance.report(Path(sys.argv[2]))
        else:
            os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
            cases = sys.argv[4:] or CASES
            with TemporaryDirectory() as tmp:
                balance.measure(Path(tmp), list(map(Path, sys.argv[2:4])),
                                [("prepared", c) for c in cases], prepare)
