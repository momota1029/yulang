"""Exercise every function on two bits from Yuami source through the register VM."""
from itertools import product
from pathlib import Path
import sys

root = Path(sys.argv[1])
root.mkdir()


def pair(x):
    return str((bool(x & 1), bool(x & 2))).lower()


for code in range(256):
    image = [(code >> (2 * x)) & 3 for x in range(4)]
    a, b, c, d = map(pair, image)
    body = f"if y: (if x: {d} else: {c}) else: (if x: {b} else: {a})"
    source, expected = [], []
    for seed, n in product(range(4), range(64, 68)):
        x = seed
        for _ in range(n):
            x = image[x]
        source.append(rf"say: (0..<{n}).fold {pair(seed)} \(x,y) i -> {body}")
        expected.append(pair(x))
    (root / f"map_{code:03d}.yu").write_text("\n".join(source) + "\n")
    (root / f"map_{code:03d}.out").write_text("\n".join(expected) + "\n")
