"""Count past either end, keep aliases alive, and vary the back edge."""
from itertools import product
from pathlib import Path
import runpy
import sys

defs = runpy.run_path(str(Path(__file__).with_name("split.py")))
cut = defs["CUT"]
cases = {
    "plain": cut,
    "swapped": defs["SWAP"],
    "increment": cut.replace("out+[x]", "out+[x+1]"),
    "prepend": cut.replace("out+[x]", "[x]+out"),
    "sparse": cut.replace("n-1", "n-2"),
}
lists = [list(xs) for n in range(6) for xs in product((-1, 0, 1), repeat=n)]
counts = [-3, 0, 1, 2, 3, 4, 5, 6, 100, 9223372036854775807]


def reference(mode, xs, n, out):
    if mode == "sparse":
        n = n//2 if n % 2 == 0 else -1
    k = min(n, len(xs)) if n >= 0 else len(xs)
    left = xs[:k]
    if mode == "increment":
        left = [x+1 for x in left]
    if mode == "prepend":
        left = left[::-1]+out
    else:
        left = out+left
    pair = (left, xs[k:])
    return pair[::-1] if mode == "swapped" else pair


folder = Path(sys.argv[1])
folder.mkdir(parents=True, exist_ok=True)
for mode, src in cases.items():
    path = folder / f"{mode}.yu"
    path.write_text(src + f"""my lists = {lists}
my counts = {counts}
for xs in lists:
    for n in counts:
        say: cut([],xs,n)
        say: cut([42],xs,n)
    say xs
""")
    with path.with_suffix(".out").open("w") as out:
        for xs in lists:
            for n in counts:
                for start in ([], [42]):
                    print(reference(mode, xs, n, start), file=out)
            print(xs, file=out)
