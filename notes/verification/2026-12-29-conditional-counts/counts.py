"""One integer update conditional on an independent row."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-column-scans"))
import balance

CASES = ("mask", "down", "match", "false", "bits", "fold", "vary", "each")


def prepare(folder, name, mode, n=200000):
    expr = "std::int::mod(i,1021)*0.25-112.0"
    xs = [(i%1021)*0.25-112.0 for i in range(n)]
    if name == "bits":
        expr = f"({expr})>0.0"
    elif name == "match":
        expr = "std::int::mod(i,1021)-448"
    base = rf"""my xs = (0..<{n}).map: \i -> {expr}
my n = builtin::length xs"""
    test = {"down": "11.5<xs[i]", "match": "xs[i]==0", "false": "not (xs[i]>0.0)",
            "bits": "xs[i]"}.get(name, "xs[i]>0.0")
    change = {"down": "$s-3", "match": "7+$s", "vary": "$s+i", "bits": "$s+5"}.get(name, "$s+1")
    init = 0 if name == "mask" else 17
    step = f"if {test}: &s = {change}" if name != "each" else "&s = $s+1"
    body = f"""my $s = {init}
for i in 0..<n:
    {step}
my p = $s"""
    if name == "fold":
        body = r"""my p = xs.fold 17: \s x -> if x < 0.0: s else: s+1"""
    v = init
    for i, x in enumerate(xs):
        if name == "down":
            v -= 3 * (x > 11.5)
        elif name == "match":
            v += 7 * (x == 0.0)
        elif name == "false":
            v += x <= 0.0
        elif name == "fold":
            v += x >= 0.0
        elif name == "vary":
            v += i * (x > 0.0)
        elif name == "bits":
            v += 5 * (x > 0.0)
        elif name == "each":
            v += 1
        else:
            v += x > 0.0
    src, out = (folder / f"{name}.{end}" for end in ("yu", "out"))
    src.write_text(f"{base}\nsay 0\n{body}\nsay 1\nsay p\n")
    out.write_text(f"0\n1\n{v}\n")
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
