"""Read backwards. Grow the accumulator on either side or by spreading."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-complete-pairs"))
from copies import report, run

NAMES = ("append", "front", "spread", "rational", "rational-front", "short", "long")


def write(folder, name, n=None):
    n = n or {"short": 1250, "long": 10000}.get(name, 5000)
    rat = "rational" in name
    base = "rat" if rat else "float"
    front = "front" in name or name == "spread"
    value = f"column[{n - 1}-i]"
    expr = f"[{value}]+a" if front else f"a+[{value}]"
    if name == "spread":
        expr = f"[{value},..a]"
    src = folder / f"{name}.yu"
    src.write_text(rf"""my pick (column:list {base}) =
    my add a i = if std::int::mod(i,11)>0: {expr} else: a
    my initial = (0..<1).map: \i -> {value}
    (1..<{n}).fold initial add
my xs:list {base} = (0..<{n}).map: \i -> i
my ys = pick xs
say (builtin::length ys,ys[0],ys[(builtin::length ys)-1])
""")
    ids = [n-1-i for i in range(n) if not i or i % 11]
    if front:
        ids.reverse()

    def show(i):
        return f"{i}/1" if rat else str(float(i))

    out = src.with_suffix(".out")
    out.write_text(f"({len(ids)}, {show(ids[0])}, {show(ids[-1])})\n")
    return src, out


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as folder:
            run(Path(folder), list(map(Path, sys.argv[1:3])), NAMES, write)
