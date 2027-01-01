"""Control sharing, arity and result consumption independently."""
from itertools import product
from pathlib import Path
import sys

root = Path(sys.argv[1])
flat = root / "flat"
flat.mkdir()
for width, uses in product((4, 8, 16, 32, 64, 128), (8, 16, 32, 64, 128)):
    items = ",".join(["x"] * width)
    fields = ",".join(f"p.{(5 * i) % width}" for i in range(uses))
    src = f"our f x = {{my p = ({items}); ({fields})}}\nsay: f 2\n"
    (flat / f"flat{width:03}-{uses:03}.yu").write_text(src)

extra = root / "spines"
extra.mkdir()
definitions = [
    ("x y z = (x,y,z)", "f a b c"),
    ("x y z = (x,y,z)", "(f a b) c"),
    ("x y z = (x,y,z)", "f a b: c"),
    ("x y z = (x,y,z)", "f(a,b,c)"),
    ("x y z = (x,y,z)", "f a b(c)"),
    ("x y z = (x,y,z)", "f a b c a"),
    ("x y = x+y", "f a b"),
    ("x y z = {say x; say z; y}", "f a b c"),
    ("x y = x y", r"f (\z -> z) a"),
    ("g x y = g x y", r"f (\p q -> (p,q)) a b"),
    ("g x y = g (g x y) y", r"f (\p q -> {say p; q}) a b"),
    ("x y = x", r"f (\k -> k) a b"),
    ("x y = x", r"f (\k t -> (k,t)) a b c"),
    ("x {y = 4} z = x+y+z", "f a(y=b,c)"),
    ("x {y = 4} z = x+y+z", "f a(c)"),
    ("{x = 4} y z = x+y+z", "f(x=a) b c"),
    ("x y z = (x.0,y.1,z)", "f (a,b) (b,c) a"),
    ("x y z = (x.0,y.1,z)", "f a b c"),
    ("x y z = if z: x else: y", "f a b c"),
    ("x y z = (x,y,z)", "{my g = f a; g b c}"),
    ("x y z = (x,y,z)", "{my g = f a b; (g c,g 1)}"),
    ("x y = (x,y)", "f a: f b c"),
]
arguments = ("2 3 4", "2 3 true", 'true "a" [3,4]', "(1,2) (3,4) false")
for i, ((definition, use), args, repeat) in enumerate(product(definitions, arguments, (1, 2, 6))):
    body = use if repeat == 1 else "(" + ",".join([use] * repeat) + ")"
    (extra / f"call{i:04}.yu").write_text(
        f"our f {definition}\nour h a b c = {body}\nsay: h {args}\n"
    )

items = ("x,x,x,x", "x,true,x,x", "x,x,(x,x),x", "x,[x],x,x",
         r"x,x,(\a -> a),x", "x,x+1,x,x", "x,x,4,5.0")
reads = ("p.0", "p.1+1", "p.2", "p.3", "p.4", "p.0 3", "p.2.1",
         "p.1[0]", "p.0+1", "if p.0: 1 else: 2", "p.0.show")
for i, (values, read, arg) in enumerate(product(items, reads, ("2", "true", "(3,4)", "[1]"))):
    result = f"(p.0,p.1,{read},p.0,p.3,p.0,p.1,p.0)"
    src = f"our f x = {{my p = ({values}); {result}}}\nsay: f {arg}\n"
    (extra / f"read{i:04}.yu").write_text(src)

# Interleave selections across two receivers and other product constraints.
interleave = root / "interleave"
interleave.mkdir()
left = ("x,x,3,y", "y,y,x,x", "x,x,y,4.0", "x,3,y,true", "x,x,y,[y]")
right = ("x,4,y,5", "y,x,x,y", "x,y,3.0,4", "y,y,x,x")
choices = ("p.0", "p.3+q.0", "if b: p.0 else: q.2", "[q.0,p.2]",
           "if b: (q.1,p.0) else: (p.3,q.2)", "q.0 p.0")
args = ("true 3 5", "false 4 1.5", "true true 2", r"false (\i -> i) 4")
for i, (a, b, read, call) in enumerate(product(left, right, choices, args)):
    src = (f"our f b x y = {{my p = ({a}); my q = ({b}); my z = p.0; "
           f"(z,q.2,{read},p.2,q.1,p.1,q.0,p.3,q.1,p.0,q.2,p.0)}}\nsay: f {call}\n")
    (interleave / f"alias{i:04}.yu").write_text(src)
