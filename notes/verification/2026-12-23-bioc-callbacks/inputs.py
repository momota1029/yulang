"""Create the comparison inputs and byte-exact standard output from the repo root."""
import math
import runpy
import sys
from decimal import Decimal
from pathlib import Path


def prepare(folder):
    notes = Path(__file__).resolve().parent.parent
    # This creates a new directory and the external 800-declaration library.
    runpy.run_path(str(notes / "2026-12-22-inference-costs/libraries.py"))["generate"](folder)

    def write(name, text):
        (folder / name).write_text(text, encoding="utf-8")

    write("disk_160.out", "154081.0\n")
    write("mean.yu", "use std::stats::methods::*\nsay: [2,3,4].mean\n")
    write("mean.out", "3.0\n")
    view = Path("examples/bioc/views.md").read_text(encoding="utf-8")
    write("views.out", view.split("```text\n", 1)[1].split("```", 1)[0])
    note = (notes / "2026-12-23-fold-sparse-bioc.md").read_text(encoding="utf-8")
    section = note.split("### 縦長と横長の入力", 1)[1]
    write("wide-and-tall.yu", section.split("```yulang\n", 1)[1].split("```", 1)[0])
    values = [505.96442562693545, 379.47331922020385, 252.98221281346773, 126.49110640673386]
    assert all(abs(x / (k * math.sqrt(16000)) - 1) < 3e-11 for x, k in zip(values, [4, 3, 2, 1]))
    row = ", ".join(format(Decimal.from_float(x), "f") for x in values)
    write("wide.out", f"[{row}]\n" * 2)

    levels = "".join("    " * i + f"[1,2].map: \\x{i} ->\n" for i in range(7))
    write("matrix-map.yu", levels + "    " * 7 + "say 1\n" + "    " * 7 + "42\n")
    write("matrix-map.out", "1\n" * 128)
    write("scalar.yu", r"""my f x y = if x < y: x+1.0 else: x-1.0
my total n =
    (0..<n).fold 0.0: \s i -> f s 100.0
say: total 500000
""")
    write("scalar.out", "100.0\n")

    functions = r"""my affine k = \x -> if x<70000: k*x+1 else: x-k
my quadratic x = x*x-5
"""
    write("higher.yu", r"""my total n f = (0..<n).fold 0: \s x -> s+f x
""" + functions + """say: total 200000 (affine 2)
say: total 200000 quadratic
say: total 200000 (affine 7)
""")
    write("mapped.yu", r"""my calculate f =
    my values = (0..<200000).map: \i -> f (i+1)
    say (values[0], values[79999], values[199999])
""" + functions + """calculate (affine 2)
calculate quadratic
calculate (affine 7)
""")

    def affine(k):
        return lambda x: k * x + 1 if x < 70000 else x - k

    callbacks = (affine(2), lambda x: x * x - 5, affine(7))
    write("higher.out", "".join(f"{sum(map(f, range(200000)))}\n" for f in callbacks))
    write("mapped.out", "".join(f"{f(1), f(80000), f(200000)}\n" for f in callbacks))


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
