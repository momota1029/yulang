"""Read-only checks. Keep the same input while adding comparisons."""
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
base = runpy.run_path(str(D.parent / "2026-12-29-packed-checks/validate.py"))
balance = base["balance"]


def prepare(folder, key, mode):
    case, size = key.split("-")
    if case not in ("three", "four"):
        return base["prepare"](folder, key, mode)
    path, out = base["prepare"](folder, "two-" + size, mode)
    extra = '    if x < -10.0: builtin::abort "small"\n'
    if case == "four":
        extra += '    if x > 5.0: builtin::abort "large"\n'
    src = path.with_name(key + ".yu")
    src.write_text(path.read_text().replace("my p = 7", extra + "my p = 7"))
    ref = src.with_suffix(".out")
    ref.write_bytes(out.read_bytes())
    return src, ref

if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1:2] == ["--blocks"]:
        balance.COUNT = int(sys.argv[2])
        if balance.COUNT < 4 or balance.COUNT % 4:
            raise ValueError("expected a positive multiple of four")
        del sys.argv[1:3]
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "prepared")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", key) for key in sys.argv[3:]], prepare)
