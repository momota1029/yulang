"""All short three-valued inputs plus runs ending around powers of two."""
from itertools import product
from pathlib import Path
import random
import runpy
import sys

D = Path(__file__).resolve().parent
reference = runpy.run_path(str(D.parent / "2026-12-29-sorted-prefix/edge.py"))["check"]


def cases():
    for n in range(8):
        for items in product((-1.0, 0.0, 1.0), repeat=n):
            yield list(items)
    rng = random.Random(20261229)
    for e in range(3, 11):
        for n in (2**e-1, 2**e, 2**e+1):
            for period in (1, 2, 3, 7, n//2, n-1):
                down = [float((n-1-i)//period) for i in range(n)]
                yield down
                yield [(-0.0 if i % 2 else 0.0) if x == 0 else x
                       for i, x in enumerate(down)]
                down = down.copy()
                down[-2] = -2.0
                yield down
            for p in [1, 2, n//2-1, n//2, n//2+1, n-3, n-2, n-1]:
                a = sorted(float(rng.randrange(8)) for _ in range(p))
                b = sorted(float(rng.randrange(8)) for _ in range(n-p))
                yield a + b
                yield [float(i+1) for i in range(p)] + [-float(i//2) for i in range(n-p)]
                if len(b) > 2:
                    yield a + b[:-1] + [-1.0]


def generate(folder):
    folder.mkdir(exist_ok=True)
    rows, size, total, count = [], 0, 0, 0

    def write():
        path = folder / f"group-{count:04}.yu"
        path.write_text("use std::stats::*\n"
                        "my both(xs:list float) = (order xs,rank xs)\n"
                        f"my rows:list (list float) = {rows}\n"
                        "say: rows.map: "+r"\xs -> both xs"+"\n")
        path.with_suffix(".out").write_text(str([reference(xs) for xs in rows])+"\n")

    for xs in cases():
        if len(rows) == 128 or size+len(xs) > 4096:
            write()
            rows, size = [], 0
        rows.append(xs)
        size += len(xs)
        total += len(xs)
        count += 1
    if rows:
        write()
    print(count, total)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
