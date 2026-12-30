"""Run python3 controls.py CASES, where CASES contains the .out files from trees.py."""

from functools import reduce
from pathlib import Path
import sys
from time import perf_counter_ns


def build(lo, hi):
    if hi <= lo:
        return None
    mid = (lo + hi) // 2
    return build(lo, mid), mid, build(mid + 1, hi)


def walk(tree, z, visit):
    if tree is None:
        return z
    left, v, right = tree
    a = walk(left, z, visit)
    b = visit(a, v)
    return walk(right, b, visit)


def mix(z, v):
    return (z * 31 + v) % 1_000_003


def inorder():
    tree = build(1, 2048)
    return reduce(lambda s, seed: s + walk(tree, seed, mix), range(6), 0)


def above(tree, k):
    def visit(z, v):
        return z + v if v > k else z

    return walk(tree, 0, visit)


def captured():
    tree = build(1, 2048)
    return reduce(lambda s, i: s + above(tree, 350 * i), range(6), 0)


def grow(i, n):
    if n == 1:
        return ("input",) if i % 11 == 0 else ("lit", i)
    half = n // 2
    a = grow(i, half)
    b = grow(i + half, half)
    return ("sub", a, b) if i % 3 == 0 else ("add", a, b)


def evaluate(x, tree):
    tag = tree[0]
    if tag == "lit":
        return tree[1]
    if tag == "input":
        return x
    if tag == "add":
        return evaluate(x, tree[1]) + evaluate(x, tree[2])
    return evaluate(x, tree[1]) - evaluate(x, tree[2])


def expr():
    tree = grow(1, 1024)
    return reduce(lambda s, x: s + evaluate(x, tree), range(1, 9), 0)


def main(cases):
    rows = []
    for case in (inorder, captured, expr):
        name = case.__name__
        expected = int((cases / f"{name}.out").read_text(encoding="utf-8"))
        # Group -1 is the warmup. Keep checks and output outside the interval.
        for group in range(-1, 6):
            for run in range(16):
                start = perf_counter_ns()
                answer = case()
                elapsed = perf_counter_ns() - start
                if answer != expected:
                    raise ValueError(f"{name} group {group} run {run} got {answer}, expected {expected}")
                if group >= 0:
                    rows.append(f"{name}\t{group}\t{run}\t{elapsed}")
    print("\n".join(rows))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
