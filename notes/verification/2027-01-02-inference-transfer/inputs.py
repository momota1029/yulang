"""Three independent prefixes of the fixed corpus, one longer group and controls."""
from pathlib import Path
import sys

src, dst, extra = map(Path, sys.argv[1:])
for name in ("algebra", "branches", "tuples"):
    lines = (src/(name+".yu")).read_text().splitlines()[:64]
    assert len(lines) == 64 and all(line.startswith("our f") for line in lines)
    (dst/(name+".yu")).write_text("\n".join(lines)+"\n")


def function(i):
    outputs = [f"(x+{i+j})*(y-{j+1}) + (x+y)" for j in range(8)]
    return f"our g{i} x y = (" + ", ".join(outputs) + ")"


(dst/"long.yu").write_text("\n".join(map(function, range(64)))+"\n")
for name, suffix in {
    "bound": "(x:int):int = if x>0: x+1 else: x-1",
    "float": "(x:float) = (x+1)*(x-2)",
    "floats": "x = x + 0.5",
    "external": "x = helper x",
}.items():
    (extra/(name+".yu")).write_text("".join(f"our f{i} {suffix}\n" for i in range(64)))
