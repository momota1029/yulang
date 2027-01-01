"""Exercise matching, nested returns, sharing, cycles and rejection in the public checker."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
for depth in (1, 2, 5, 12):
    defs = ["our echo x = x", "our choose b x y = if b: x else: y", "our w0 x = echo x"]
    for i in range(depth):
        defs.append(f"our w{i+1} x = choose true (w{i} x) (echo x)")
    for j, term in enumerate([
            "say (f 1, f true, f \"aaa\")",
            "say (f 1 + 1, if f true: 1 else: 0)",
            "say (f 1 + 1, f true + 1)",
            "say (if f 1: 1 else: 0)",
            "say (f (1,true), f [true,false])",
            "say (f (f true),f (f (f 2)))",
            "say (f 1.5, f 1, f 2.5)",
            "my pick = choose false\nsay (pick (f 3) (f 2))",
            "our loop x n = if n == 0: f x else: loop (f x) (n-1)\nsay (loop 3 2)",
            "our both x = (f x, f true)\nsay (both 1)",
            "our apply h x = h (h x)\nsay (apply f true, apply f 3)",
            "our log x = {say x; f x}\nsay (log 2, log true)",
            "say (f (choose true 1 true) + 1)",
            "our bad x = {my z = (f true) + 1; f x}\nsay (bad 1)",
            "our captured x = {my h y = f x; (h 2, h false)}\nsay (captured 1)",
        ]):
        path = out / f"d{depth:02}-{j:02}.yu"
        path.write_text("\n".join([*defs, f"our f x = w{depth} x", term, ""]))
