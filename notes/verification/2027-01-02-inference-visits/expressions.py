"""Check infix grouping, competing operators, dispatch and failure sites."""
from itertools import product
from pathlib import Path
import sys


def programs():
    for (left, right), op, gap, arg in product(
        (("x", "2"), ("step x", "step(2)"), ("(x+1)", "x"),
         ("x", "step"), ("-x", "x"), ("x", "x * 2")),
        ("+", "-", "*", "==", "<", ">=", "and", "or", "..", "|"),
        ("", " ", "   "),
        ("4", "1.5", "true", "[2,3]"),
    ):
        yield f"my step(y) = y\nour f x = {left}{gap}{op}{gap}{right}\nsay: f {arg}\n"
    for declaration, body in product(
        (r"infix (~) 2.0.0 2.0.1 = \a -> \b -> (a,b)",
         r"lazy infix (keep) 1.0.0 1.0.1 = \x -> \y -> x()"),
        ("引数 ~ 2", "引数 keep (1+true)", "引数 ~ 3 + 4", "1 + 引数", "引数 keep 3"),
    ):
        yield f"{declaration}\nour f 引数 = {body}\nsay: f 3\n"


out = Path(sys.argv[1])
out.mkdir()
for i, program in enumerate(programs()):
    (out / f"operator{i:04}.yu").write_text(program)
