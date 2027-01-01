"""Both selects are independent or a later select needs the first result."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
for n in [1, 16, 64]:
    for label, rhs in [
        ("parallel", r"((0..<n).fold [1] (\s x -> s), [1].fold 0 (\s x -> s+x))"),
        ("composed", r"((0..<n).fold [1] (\s x -> s)).fold 0 (\s x -> s+x)"),
    ]:
        src = "".join(f"pub f{i} n = {rhs}\n" for i in range(n)) + "say: f0 2\n"
        (out / f"{label}{n:03}.yu").write_text(src)
