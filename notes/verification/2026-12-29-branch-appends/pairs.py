"""Read backwards through two typed columns and share the initial list."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-complete-pairs"))
from copies import report, run
from probe import write as columns


def prepare(folder, name, n=5000):
    src, _ = columns(folder, "pick" if name == "reversed" else name, n)
    code = src.read_text()
    if name == "reversed":
        code = code.replace("if keep i: a+[column[i]] else: a", "if not (keep i): a else: a+[column[i]]")
    for col in ("column", "xs", "ys"):
        code = code.replace(f"{col}[i]", f"{col}[n-1-i]")
    src = folder / f"{name}.yu"
    src.write_text(code)
    ids = [n-1-i for i in range(n-100) if i % 89 != 1]
    target = src.with_suffix(".out")
    target.write_text(str((len(ids),len(ids),0.25*ids[0]-1024.0,1.0+ids[-1]*0.0625))+"\n")
    return src, target


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as folder:
            run(Path(folder), list(map(Path, sys.argv[1:3])),
                ["pick", "reversed", "empty", "flat", "twice"], prepare)
