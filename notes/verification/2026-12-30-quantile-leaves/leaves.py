"""Use one compiled runtime for both policies on the same prepared columns."""
from pathlib import Path
import runpy
import sys

D = Path(__file__).resolve().parent
shared = runpy.run_path(str(D.parent / "2026-12-29-partition-readers/levels.py"))


def variant(path):
    select = shared["variant"](path)

    def local(order, option):
        level, threshold = option.split("-")
        program = select(order, level)
        start = "if m < 128 or m > $remaining:"
        assert program.count(start) == 1
        return program.replace(start, f"if m < {int(threshold)} or m > $remaining:")
    return local


if __name__ == "__main__":
    trial = len(sys.argv) > 2 and not sys.argv[1].startswith("--")
    shared["other"]["run"](shared["task"], variant(Path(sys.argv[2])) if trial else None)
