"""Arguments with equal and wider layouts, mixed polarity and competing uses."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
for index, body in enumerate([
    "p.x", "(p.x,p.y)", "p.x+p.y", "(p.y,p.x,p.x)",
    "if p.x: p.y else: p.y", "p.x p.y", "p.x.0", "p.x[0]",
    "{my x:int=p.x; (x,p.y)}", "(p,p.x)", "p.x+1.5",
    "if p.y: p.x else: 3",
]):
    for j, value in enumerate([
        "{x:1}", "{x:1,y:2}", "{x:1.5,y:2}", "{x:true,y:4}",
        "{y:true,x:2}", "{x:1,y:2,z:true}", "{y:2}", "{x:(1,2),y:1}",
        "{x:[1,2],y:2}", r"{x:(\i -> i+1),y:2}",
    ]):
        for k, expr in enumerate([
            "read t", "read(t)", "read (hop (hop t))",
            "hop (read t)", "(read t,read t)", "(read t,t)",
            "read (if true: t else: {x:1,y:2})",
            "read (hop (if true: t else: {x:false,y:2}))",
        ]):
            source = (
                f"our hop x = x\nour read p = {body}\n"
                f"our run t = {expr}\nsay: run {value}\n"
            )
            (out / f"demand{index:02}-{j}-{k}.yu").write_text(source, encoding="utf-8")
