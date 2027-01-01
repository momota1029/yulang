"""Use the public checker and increase just the depth of forwarding."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
for n in [0, 1, 2, 4, 8, 16, 32, 64, 128]:
    term = "x"
    for _ in range(n):
        term = f"echo ({term})"
    (out / f"forward{n:03}.yu").write_text(
        f"our echo x = x\nour chain x = {term}\nsay: (chain 2, chain true)\n")
