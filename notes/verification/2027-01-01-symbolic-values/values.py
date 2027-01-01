"""Cross type guards, unused arguments, graph boundaries and consumers."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
heads = """our echo x = x
our first x y = x
our choose b x y = if b: x else: y
our bit (x: bool) = x
our second x y = y
our fmt (x: float) = x
our log x = {say x; x}
"""
for i, rhs in enumerate([
    "echo x", "echo (echo x)", "choose b (echo x) (echo y)",
    "echo (if b: x else: y)", "echo (if b: echo x else: y)",
    "choose (echo b) y (echo x)", "choose b x x", "choose b (echo 1) (echo x)",
    "choose true (echo x) (echo 1.5)", "choose false true y",
    "first (echo x) (bit b)", "first x (bit 1)", "first x (bit (echo 42))",
    "first x (choose b y 1)", "first x (choose 1 y 1)",
    "first x (log b)", "first x (if b: y else: 1)", "fmt (echo x)",
    "choose b (fmt x) (fmt y)", "choose (bit b) (echo x) (echo y)",
    "second (bit x) (bit x)", "choose b (choose b x y) x", "echo (if x: b else: b)",
    "first (echo x) (choose (echo b) (echo y) (echo 0.5))", "echo (x, y)",
    "echo [x,y]", "echo (echo x, echo b)", "choose b (log x) (echo y)",
    "echo (if b: 1 else: 1.25)", "echo (if b: echo 1.5 else: x)",
    "first (choose true x y) (bit (echo b))", "first x (first b (fmt y))",
    "first (echo (if b: x else: y)) (bit b)", "choose false (echo x) (echo y)",
    "echo (choose b (echo x) (echo y))", "first (second y x) (first b y)",
]):
    for j, use in enumerate([
        "say: (f true 1 2, f false true false)",
        'say: f true "foo" "bar"', "say: f 1 1 2",
        "say: f false 1.5 2 + 1.5", "say: f true true 2 + 3",
        "say: (f true 1 1.25, f false 2.5 2)",
        "say: f true (1,2) (3,4)", "say: f true [1,2] [3,4]",
        "say: if f true 1 2: 1 else: 2",
        "my pick = f true\nsay: pick 2 3",
        "our h x = f true x x\nsay: h 1",
        "say: f true echo echo 3",
    ]):
        (out / f"s{i:02}-{j:02}.yu").write_text(heads + f"our f b x y = {rhs}\n{use}\n")
