"""Fix the argument and result types of the step explicitly."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from orders import NAMES, write, report, run


def annotated(folder, name, n=None):
    src, out = write(folder, name, n)
    item = "rat" if "rational" in name else "float"
    data = src.read_text().replace("my add a i =", f"my add(a:list {item}, i:int): list {item} =")
    src.write_text(data)
    return src, out


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as folder:
            run(Path(folder), list(map(Path, sys.argv[1:3])), NAMES, annotated)
