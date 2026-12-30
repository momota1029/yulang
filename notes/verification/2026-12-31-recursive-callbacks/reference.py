"""Run python3 reference.py CASES, where CASES contains the .out files from cases.py."""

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


def weighted(tree, i):
    def add(z, v):
        return z + i*v

    return walk(tree, i, add)


def capture():
    tree = build(1, 8)
    return reduce(lambda s, i: s + weighted(tree, i), range(512), 0)


class Stop(Exception):
    pass


def handled(tree, i, early):
    state = i

    def step(z, v):
        nonlocal state
        reply = v + state
        if early and state > 20:
            raise Stop(reply)
        state += 1
        return z + reply

    try:
        answer = walk(tree, i, step)
    except Stop as stop:
        return stop.args[0]
    return answer + state


def resume():
    tree = build(1, 32)
    return reduce(lambda s, i: s + handled(tree, i, False), range(32), 0)


def cut():
    tree = build(1, 32)
    return reduce(lambda s, i: s + handled(tree, i, True), range(32), 0)


def main(cases):
    rows = []
    for case in (capture, resume, cut):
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
