"""Exercise repeated and distinct products at the flat/graph boundary."""
from itertools import product
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
definitions = (
    ("b.0", "1"),
    ("(c.1,d.0)", "(1,2)"),
    ("(b.1,(d.0,a.1))", "(1,(2,3))"),
)
for width, style, kind, order, bad in product((17, 33, 67), range(2), range(3), range(2), range(2)):
    name = f"alias{width}_{style}{kind}{order}{bad}.yu"
    left = ",".join(str(i) for i in range(width))
    right = ",".join(str(90 - i) for i in range(width))
    result, witness = definitions[kind]
    call = ("pick x y x y", "pick(x,y,x,y)")[style]
    args = ["p p", "p q", "q p", "q q"]
    if order:
        args = args[1:] + args[:1]
    calls = ",".join("via " + arg for arg in args)
    lines = [
        f"my pick a b c d = {result}",
        f"my via x y = {call}",
        f"my p = ({left})",
        f"my q = ({right})",
        f"say: ({calls})",
    ]
    if bad:
        lines += [f"my expect x = if true: x else: {witness}", "say: (expect (via p q)) + true"]
    (out / name).write_text("\n".join(lines) + "\n")
