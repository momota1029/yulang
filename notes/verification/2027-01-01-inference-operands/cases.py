"""Vary scope, projection, dispatch and first failing source sites."""
from itertools import product
from pathlib import Path
import sys


def programs():
    for name, body, arg, f in product(
        ("x", "引数"),
        ("{n}", "step {n}", "(step {n},step   {n})", "step 2", "step 2.5",
         "step({n})", "step (step {n})", "({n},  {n}, 3,  3.0)",
         "step {n} 1", "step 1 {n}", "({n},step {n},step 1.5)"),
        ("4", "2.5", "true", "[]", "(3,4)"),
        ("my step y = y", "my step y = y+1", "my step(y:float) = y"),
    ):
        yield f"{f}\nour run {name} = {body.format(n=name)}\nsay: run {arg}\n"

    for head, pattern, declaration in product(
        ("", "enum color = red | blue\nuse color::*\n"),
        ("red", "x", "x,red", "nil", "true", "_", "x:int", "x as y", "(x,red)"),
        ("our f({p}) = 1", "our f = \\({p}) -> 1", "mod m:\n    pub f({p}) = 1"),
    ):
        yield head + declaration.format(p=pattern) + "\nsay 3\n"

    for name, value, use in product(
        ("x", "(x,_)", "(_,x)", "((x,_),_)", "x as y", "x:int"),
        ("id 1", "id (1,true)", "id ((1,2),3)", "id []", "id (id 2.0)"),
        ("say x", "say: id x", "say: x+1"),
    ):
        yield f"my id v = v\nmy {name} = {value}\n{use}\n"


out = Path(sys.argv[1])
out.mkdir()
for index, program in enumerate(programs()):
    (out / f"operand{index:04}.yu").write_text(program, encoding="utf-8")
