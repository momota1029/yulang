"""Check the public library with an independent stable key sort and exact half-ranks."""
from pathlib import Path
import random
import sys


def cases():
    rng = random.Random(20261229)
    for n in (0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65,
              126, 127, 128, 129, 255, 256, 257, 513):
        yield [0.0 if i & 1 else -0.0 for i in range(n)]
        yield [(i // 3) * 0.25 for i in range(n)]
        yield [((n-i) // 4) * 0.25 for i in range(n)]
        yield [rng.randrange(33) * 0.25 for i in range(n)]
        splits = {2**k+j for k in range(10) for j in (-1, 0, 1)}
        for p in sorted(splits | {n-1, n//2, n-2}):
            if 0 < p < n:
                xs = [float(i//2) for i in range(p)]
                xs.append(-1.0)
                xs.extend(rng.randrange(n) * 0.25 for _ in range(n-p-1))
                yield xs


def check(xs):
    ids = sorted(range(len(xs)), key=xs.__getitem__)
    low, high = {}, {}
    for j, i in enumerate(ids):
        low.setdefault(xs[i], j)
        high[xs[i]] = j
    ranks = [0.5 * (2 + low[x] + high[x]) for x in xs]
    return ids, ranks


def generate(folder):
    folder.mkdir(exist_ok=True)
    data = list(cases())
    for batch in range(0, len(data), 40):
        src = ["use std::stats::*", "my both(xs:list float) = (order xs, rank xs)"]
        out = []
        for xs in data[batch:batch+40]:
            src.append(f"say: both {xs}")
            out.append(str(check(xs)))
        path = folder / f"case-{batch}.yu"
        path.write_text("\n".join(src)+"\n")
        path.with_suffix(".out").write_text("\n".join(out)+"\n")
    print(len(data), sum(map(len, data)))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
