"""All lists of length 0 to 6 on three keys, plus suffix and pair boundaries."""
from itertools import product
from pathlib import Path
import sys

PROGRAM = r"""my shape xs = case xs:
    [] -> -1
    [a] -> a
    [0, ..rest] -> builtin::length rest
    [a, ..middle, b] -> 100*a + 10*b + builtin::length middle
my trail xs acc = case xs:
    [] -> acc
    [x, ..rest] -> trail rest (acc+[shape xs])
my route left right = case (left, right):
    ([], _) -> 3
    (_, []) -> 4
    ([a,..u], [b,..v]) if a < b -> builtin::length u
    ([a,..u], [b,..v]) -> 10 + builtin::length v
my probe xs ys =
    say: (shape xs, trail xs [], route xs ys, xs, ys)
"""


def shape(xs):
    if not xs:
        return -1
    if len(xs) == 1:
        return xs[0]
    if xs[0] == 0:
        return len(xs)-1
    return 100*xs[0] + 10*xs[-1] + len(xs)-2


def route(xs, ys):
    if not xs:
        return 3
    if not ys:
        return 4
    return len(xs)-1 if xs[0] < ys[0] else len(ys)+9


if __name__ == "__main__":
    root = Path(sys.argv[1])
    root.mkdir(exist_ok=True)
    lists = [list(t) for n in range(7) for t in product((-1, 0, 2), repeat=n)]
    inputs = [(xs, lists[(i*136+13) % len(lists)]) for i,xs in enumerate(lists)]
    inputs += [([0]*k, [2]*(k+1)) for k in (7,8,9,31,32,33,63,64,65,127,128,129)]
    for start in range(0, len(inputs), 48):
        lines, answers = [PROGRAM], []
        for xs,ys in inputs[start:start+48]:
            lines.append(f"probe {xs} {ys}\n")
            path = [shape(xs[i:]) for i in range(len(xs))]
            answers.append(f"({shape(xs)}, {path}, {route(xs, ys)}, {xs}, {ys})\n")
        name = root / f"lists-{start}.yu"
        name.write_text("".join(lines))
        name.with_suffix(".out").write_text("".join(answers))
