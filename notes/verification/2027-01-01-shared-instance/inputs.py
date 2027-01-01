"""Vary both the repeated signature and the context in which it opens."""
from itertools import product
from pathlib import Path
import sys

root = Path(sys.argv[1])
reuse = root / "reuse"
reuse.mkdir()
for width, uses in product((2, 4, 8, 16, 32), (1, 2, 4, 16, 64)):
    args = " ".join(f"x{i}" for i in range(width))
    src = [f"our f {args} = " + "+".join(args.split())]
    src.extend(f"our g{i} {args} = f {args}" for i in range(uses))
    (reuse / f"sum{width:02}-{uses:02}.yu").write_text("\n".join(src) + "\n")

mixed = root / "mixed"
mixed.mkdir()
definitions = [
    ("x = x", "f x"),
    ("x = x+1", "f x"),
    ("x y = x+y", "f x x"),
    ("x = (x,x+1,x+2)", "f x"),
    ("x = [x,x]", "f x"),
    ("x = [1,2]", "f x"),
    ("x = {say x; x}", "f x"),
    ("x = if true: x else: 2", "f x"),
    ("g x = g (g x)", r"f (\z -> z+1) x"),
    ("x g = g x", r"f x (\z -> (z,x))"),
    ("(x,y) = (y,x)", "f (x,2)"),
    ("x = x[0]", "f [x,x]"),
    ("x = x", "(f 2,f true,f x)"),
    ("x y = (x,y)", "f x"),
]
for i, ((definition, call), copies, arg, binder) in enumerate(product(
    definitions, (2, 3, 9), ("4", "true", '"s"', "[3,4]"), ("my", "our")
)):
    src = [f"our f {definition}", f"{binder} h x = (" + ",".join([call] * copies) + ")",
           f"say: h {arg}"]
    (mixed / f"mixed{i:04}.yu").write_text("\n".join(src) + "\n")
