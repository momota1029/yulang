"""Inputs using regular script syntax. Paths under target are disposable."""

import sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)


def emit(case, code):
    (out / f"{case}.yu").write_text(code)


def declarations(fmt, n=128):
    return "".join(fmt.format(i=i) + "\n" for i in range(n))


emit("algebra", declarations("our f{i} x y = (x+{i})*(y-1) + (x+y)") + "say: f0 2 3\n")
emit(
    "callbacks",
    "our twice f x = f(f x)\n"
    + declarations("our f{i} x = twice (\\v -> v+{i}) x")
    + "say: f0 2\n",
)
emit(
    "records",
    "our value x = x.input + x.offset\n"
    + declarations("our f{i} x = value {{input:x,offset:{i},extra:true}}")
    + "say: f0 2\n",
)
emit(
    "calls",
    "our id x = x\n"
    + declarations("my x{i} = (id {i},id true,id [1,2])")
    + "say: x0\n",
)
emit(
    "processors",
    declarations('our f{i} (s:str) = ((s.trim.split ",").join "-").trim.len + {i}', 64)
    + 'say: f0 "  test  "\n',
)
emit("tuples", declarations("our f{i} (x,y) = (x,y,x+{i},y+{i})") + "say: f0 (1,2)\n")
emit("maps", declarations("our f{i} xs = xs.map: \\v -> v+{i}", 64) + "say: f0 [1,2]\n")
emit(
    "projections",
    "struct pair {left:int, right:int}\n"
    + declarations("our f{i} (p:pair) = p.left+p.right+{i}")
    + "my v = pair {left:1,right:2}\nsay: f0 v\n",
)
emit(
    "branches",
    declarations("our f{i} a x y = if a: (x+{i},y) else: (y,x+{i})")
    + "say: f0 false 3 4\n",
)
emit(
    "choices",
    "our add {offset=1} x = x + offset\n"
    + declarations("our f{i} x = (add(x), add {{offset:{i},}} x)", 64)
    + "say: f0 2\n",
)
emit(
    "callbacks2",
    "our map f xs = xs.map f\n"
    + declarations("our f{i} xs = map (\\v -> v*{i}) xs", 64)
    + "say: f0 [1,2]\n",
)
emit(
    "strings2",
    "our f (s:str) = (s"
    + ".trim" * 128
    + ", s"
    + ".trim" * 128
    + '.len)\nsay: f "  test  "\n',
)
emit(
    "arrows",
    "our id x=x\nour compose f g x = g (f x)\n"
    + declarations("our f{i} x = compose id (\\v -> v+{i}) x", 64)
    + "say: f0 2\n",
)
