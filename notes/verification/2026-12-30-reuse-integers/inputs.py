"""The previously checked 22 cases plus four exact, long integer answers."""
from pathlib import Path
from runpy import run_path
import sys

base = Path(__file__).resolve().parent.parent / "2026-12-30-recursive-window"
if __name__ == "__main__":
    target = Path(sys.argv[1])
    target.mkdir()
    prior = target / "all"
    run_path(str(base / "cases.py"))["create"](prior)
    for src in prior.iterdir():
        if src.stem not in ("flat", "product"):
            (target / src.name).write_bytes(src.read_bytes())
    exact = run_path(str(base / "compare.py"))["exact"]
    for k in (1000, 4096, 16000, 60000):
        code = f"my f n = if n < 2: n else: f(n-1) + f(n-2)\nsay: f {k}\n"
        (target / f"fib-{k}.yu").write_text(code)
        (target / f"fib-{k}.out").write_text(str(exact(k)[0])+"\n")
