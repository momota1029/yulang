"""Distinct keys in in-order traversal give the reference fold independently."""
from pathlib import Path
import sys

src = (Path(sys.argv[1]) / "ev/bst.yu").read_text()
out = Path(sys.argv[2])
out.mkdir()
src = src.split("my b0_ = clock::now()", 1)[0].replace("my a0_ = clock::now()\n", "")
assert src.count("say: f 2000") == 1
for n in (500, 2000, 8000, 16000, 32000):
    value = 7
    for key in sorted({i * 7919 % 10007 for i in range(n)}):
        value = (value * 31 + key) % 1000003
    (out / f"bst{n}.yu").write_text(src.replace("say: f 2000", f"say: f {n}"))
    (out / f"bst{n}.out").write_text(f"{value}\n")
