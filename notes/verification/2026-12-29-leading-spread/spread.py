"""Single-row growth with suffixes after a spread."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory

parent = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(parent / "2026-12-29-column-scans"))
import balance

CASES = ("last", "first", "both", "several", "typed", "pairs", "plus", "empty")


def prepare(folder, name, mode, n=2000):
    head = {"first": "[i,..a]", "both": "[i,..a,i+1]", "several": "[..a,i,i+1,i+2]",
            "plus": "a+[i]", "typed": "[..a,i+0.5]", "pairs": "[..a,(i,i+1)]"}.get(name, "[..a,i]")
    args = "(a:list float,i:int):list float" if name == "typed" else " a i"
    seed = {"typed": [12.5, 14.5], "pairs": [(12, 13), (14, 15)], "empty": []}.get(name, [12, 14])
    body = rf"""my step{args} = if std::int::mod(i,11)>0: {head} else: a
my prior = {seed}
my xs = 0..<{n}
say 0
my result = xs.fold prior step
say 1"""
    left, right = [], []
    for i in range(n):
        if i%11:
            if name in ("both", "first"):
                left.append(i)
            if name == "both":
                right.append(i+1)
            elif name == "several":
                right.extend((i, i+1, i+2))
            elif name == "pairs":
                right.append((i, i+1))
            elif name == "typed":
                right.append(i+0.5)
            elif name != "first":
                right.append(i)
    result = left[::-1] + seed + right
    def word(k):
        return str(result[k])
    if mode == "full":
        show = "say result"
        expected = "[" + ", ".join(word(k) for k in range(len(result))) + "]"
    else:
        a = len(result)
        show = f"say (builtin::length result,result[0],result[{a//2}],result[{a-1}])"
        expected = f"({a}, {word(0)}, {word(a//2)}, {word(a-1)})"
    src, out = (folder / f"{name}.{end}" for end in ("yu", "out"))
    src.write_text(f"{body}\n{show}\n")
    out.write_text(f"0\n1\n{expected}\n")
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
