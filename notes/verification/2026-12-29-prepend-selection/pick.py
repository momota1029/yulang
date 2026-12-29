"""Check both ends and spreads with a shared three-item seed."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory

parent = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(parent / "2026-12-29-column-scans"))
import balance

CASES = ("front", "spread", "back", "append", "empty", "none", "offset", "bit")


def prepare(folder, name, mode, n=None):
    if n is None:
        n = 2500 if name == "back" else 200000
    bit = name == "bit"
    base = "bool" if bit else "float"
    expr = "i>700" if bit else "i*0.5"
    item = f"column[{n-1}-i]" if name == "offset" else "column[i]"
    prior = [] if name == "empty" else ([False, True, False] if bit else [100.5, 200.5, 300.5])
    initial = str(prior).lower()
    test = "i<0" if name == "none" else "i>200"
    extend = {"spread": f"[{item},..a]", "back": f"[..a,{item}]", "append": f"a+[{item}]"}.get(name, f"[{item}]+a")
    body = rf"""my select (column:list {base}) =
    my pick(a:list {base}, i:int):list {base} = if {test}: {extend} else: a
    my prior = {initial}
    (0..<{n}).fold prior pick
my xs = (0..<{n}).map: \i -> {expr}
say 0
my result = select xs
say 1"""
    ids = [] if name == "none" else [n-1-i if name == "offset" else i for i in range(201, n)]
    values = [i>700 if bit else i*0.5 for i in ids]
    result = prior + values if name in ("back", "append") else values[::-1] + prior
    def word(k):
        return str(result[k]).lower()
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
