"""Vary caller order, input width, callbacks and aliasing across specializations."""

from itertools import product
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)


def emit(category, i, text):
    (out / f"{category}{i:03}.yu").write_text(text + "\n")


for n in (3, 4, 5, 16, 64, 99):
    coords = ",".join(f"x+{i}" for i in range(n))
    emit("fields", n, f"our values x = ({coords})\nsay: (values 1).{n-1}")


for n in (1, 2, 4, 5, 7):
    for i, ks in enumerate(((1, n, 0), (n, 0, 1), (0, 1, n))):
        args = " ".join(f"x{k}" for k in range(n))
        body = " + ".join(f"x{k}" for k in range(n))
        calls = [
            "say: apply " + " ".join("2.5" if j < k else "1" for j in range(n))
            for k in ks
        ]
        emit("caller", 10 * n + i, f"my apply {args} = {body}\n" + "\n".join(calls))


for i, (term, v, visit) in enumerate(product(
    ["f x", "f (f x)", "(x,f x)", "(f x,f x)"],
    ["1", "1.5", "true"],
    [r"\v -> v", r"\v -> v+1", "echo"],
)):
    emit("effects", i,
         f"our echo x =\n    say: x\n    x\nour run f x = {term}\nsay: run ({visit}) {v}")

for i, (body, before, after) in enumerate(product(
    ["(x.0,x.1+1,x.0)", "(x.1,x.0+1,x.0)", "(1,x.1+1,x.0)",
     "((x.1,x.0),x.1+1,x)", "(x.0,x.1+1,x.1+1)",
     "\n    my y = x.1+1\n    (x.1,y,y,x.0)"],
    ["(1,1)", "(a,a)", "(1,a)", "(1.5,2.5)"],
    ["(3,4)", "(b,a)", "(3,b)", "(b,true)", "(4.5,5.5)"],
)):
    emit("mixeduse", i, f"my f x = {body}\nmy a = 1+2\nmy b = 2+3\nsay: (f {before},f {after})")
