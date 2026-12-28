"""Change the order of the arms without changing the selected data."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-complete-pairs"))
from copies import report, run


def write(folder, name):
    n = 5000
    kind = "str" if "text" in name else "float"
    word = '"xy"' if kind == "str" else "i*0.5"
    position = "i" if name == "direct" else f"{n - 1}-i"
    element = f"xs[{position}]"
    add = f"a+[{element}]"
    test = "not (std::int::mod(i,89) == 1)"
    expr = f"if {test}: {add} else: a"
    if "reversed" in name:
        expr = f"if not ({test}): a else: {add}"
    src = folder / f"{name}.yu"
    src.write_text(rf"""my choose (xs:list {kind}) =
    my take a i = {expr}
    (0..<{n}).fold [] take
my xs = (0..<{n}).map: \i -> {word}
my p = choose xs
say (builtin::length p, p[0], p[(builtin::length p)-1])
""")
    output = src.with_suffix(".out")
    ids = [i for i in range(n) if i % 89 != 1]
    values = [0.5 * (i if name=="direct" else n-1-i) for i in ids]
    pair = ("xy, xy" if kind == "str" else f"{values[0]}, {values[-1]}")
    output.write_text(f"({len(ids)}, {pair})\n")
    return src, output


if __name__ == "__main__":
    if len(sys.argv) == 2:
        report(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as folder:
            run(Path(folder), list(map(Path, sys.argv[1:3])),
                ["first", "reversed", "text", "text-reversed", "direct"], write)
