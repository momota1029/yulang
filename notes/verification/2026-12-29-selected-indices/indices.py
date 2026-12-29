"""Exercise checked nonzero starts and the fixed-amount controls."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "2026-12-29-conditional-counts"))
import counts
from counts import balance

CASES = ("vary", "offset", "opposite", "minus", "negative", "boolean",
         "mask", "down", "fold", "match", "bits", "each")


def prepare(folder, task, mode, n=200000):
    if task in counts.CASES:
        return counts.prepare(folder, task, mode, n)
    first = -12500 if task == "negative" else 1234
    subscript = f"i-{first}" if first > 0 else f"i+{-first}"
    data = "std::int::mod(i,1021)*0.25-112.0"
    pred = f"xs[{subscript}]"
    if task == "boolean":
        data = f"({data})>0.0"
    else:
        pred += ">0.0"
    if task == "opposite":
        pred = f"not ({pred})"
    update = {"minus": "$s-i", "offset": "i+$s"}.get(task, "$s+i")
    value = 17
    for k in range(n):
        if (k%1021 > 448) != (task == "opposite"):
            value += -(k+first) if task == "minus" else k+first
    body = rf"""my xs = (0..<{n}).map: \i -> {data}
my start = {first}
my end = start+builtin::length xs
say 0
my $s = 17
for i in start..<end:
    if {pred}: &s = {update}
my p = $s
say 1
say p
"""
    src, out = (folder / f"{task}.{ext}" for ext in ("yu", "out"))
    src.write_text(body)
    out.write_text(f"0\n1\n{value}\n")
    return src, out


if __name__ == "__main__":
    if sys.argv[1] == "--inputs":
        for case in sys.argv[4:] or CASES:
            prepare(Path(sys.argv[2]), case, "prepared", int(sys.argv[3]))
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
