"""The same loop with and without a declared accumulator parameter."""
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory

parent = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(parent / "2026-12-29-column-scans"))
import balance

CASES = ("direct", "reverse", "empty", "all", "none", "int", "bit", "plain")


def prepare(folder, name, mode, n=200000):
    base = {"int": "int", "bit": "bool"}.get(name, "float")
    expr = {"int": "i", "bool": "i>700"}.get(base, "i*0.5")
    reverse = name != "direct"
    annotation = f"(a:list {base}, i:int):list {base}" if name != "plain" else " a i"
    item = f"column[{n-1}-i]" if reverse else "column[i]"
    initial = "[]" if name == "empty" else f"(0..<1).map: \\i -> {item}"
    test = {"none": "i<0", "all": "i>0"}.get(name, "column[i]" if base == "bool" else "column[i]>100")
    body = rf"""my select (column:list {base}) =
    my pick{annotation} = if {test}: a+[{item}] else: a
    my prior = {initial}
    (1..<{n}).fold prior pick
my xs = (0..<{n}).map: \i -> {expr}
say 0
my result = select xs
say 1"""
    def data(i):
        return {"float": 0.5*i, "int": i, "bool": i>700}[base]
    def keep(i):
        if not i:
            return name != "empty"
        if name in ("none", "all"):
            return name == "all"
        return data(i) if base == "bool" else data(i)>100
    ids = [n-1-i if reverse else i for i in range(n) if keep(i)]
    def word(k):
        return str(data(ids[k])).lower()
    if mode == "full":
        show = "say result"
        expected = "[" + ", ".join(word(k) for k in range(len(ids))) + "]"
    else:
        a = len(ids)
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
