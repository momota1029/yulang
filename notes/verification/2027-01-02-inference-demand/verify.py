"""Compare compressed path queries to a literal unfolding and to Yuami checks."""
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from reach import Plan, answer, explicit


def cases():
    # All pairs of formals / literal, both arms, then substitute different
    # actuals including constants, shorter trees and unequal-depth trees.
    p = Plan()
    x, y = (p.node("arg", i) for i in (0, 1))
    k = p.node("leaf", "k")
    pairs = [p.pair(a, b) for a, b in product((x, y, k), repeat=2)]
    choices = [p.node("choice", a, b) for a, b in product(pairs, repeat=2)]
    for f, a, b in product(choices, (x, k, *pairs), (y, k, *pairs)):
        p.node("call", f, a, b)
    # A named field path and its negative dual.
    r = p.node("product", {"foo": x, "bar": k})
    named = p.node("choice", r, p.node("product", {"foo": y}))
    assert answer(p.compile(["foo"])[named][0], 1) == {("arg", 0), ("arg", 1)}
    assert answer(p.compile(["bar"])[named][0], 1) is None
    # The two arms reach the SAME endpoint after one or three steps.
    # Their interval contains two, even though no path has length two.
    mixed = p.node("choice", p.pair(k, x), p.pair(x, p.pair(y, p.pair(k, x))))
    cell = p.compile([1])[mixed][0]
    assert cell == {("arg", 0, 0): (1, 3)}
    assert all(answer(cell, d) is None for d in (1, 2, 3))
    # Substitution can align unequal depths at DIFFERENT endpoints.
    body = p.node("choice", p.pair(x, x), p.pair(k, p.pair(k, y)))
    align = p.node("call", body, p.pair(k, k), y)
    assert answer(p.compile([1])[align][0], 2) == {("leaf", "k"), ("arg", 1)}
    # The same formal can be reached in different reader states.
    alt = p.node("choice", p.pair(x, x), p.pair(p.pair(x, x), x))
    both = p.node("call", alt, p.pair(k, p.pair(k, x)), y)
    assert answer(p.compile([0, 1])[both][0], 3) == {("leaf", "k")}
    return p


def differential():
    p = cases()
    trees = [p.expand(i, [("arg", 0), ("arg", 1)]) for i in range(len(p.nodes))]
    hit = miss = 0
    for m in range(1, 4):
        for word in product((0, 1), repeat=m):
            for repeat in range(m):
                rows = p.compile(word, repeat)
                stream = word + word[repeat:] * 4
                for i, tree in enumerate(trees):
                    for depth in range(5):
                        expected = explicit(tree, stream[:depth])
                        actual = answer(rows[i][0], depth)
                        assert actual == expected, (word, repeat, depth, i, expected, actual)
                        if actual is None:
                            miss += 1
                        else:
                            hit += 1
    print("explicit comparisons", hit + miss, "answers", hit, "deferred", miss)


def scale():
    # Fibonacci lengths. The producer uses adjacent blocks of unequal size.
    # Reader repeats 001, grouping is independent of both producer blocks.
    p = Plan()
    x, y = p.node("arg", 0), p.node("arg", 1)
    a, b = p.pair(x, y), p.pair(y, x)
    c, d = a, b
    previous = length = 1
    print("n depth nodes states entries min_depth max_depth formal")
    for n in range(2, 101):
        u, v = p.node("call", c, a, b), p.node("call", c, b, a)
        a, b, c, d = c, d, u, v
        previous, length = length, previous + length
        if n not in (2, 3, 4, 5, 6, 10, 20, 40, 60, 100):
            continue
        rows = p.compile([0, 0, 1])
        result = rows[c][0]
        j = (length // 3) % 2
        assert answer(result, length) == {("arg", j)}
        assert answer(result, length - 1) is None
        if n <= 6:
            tree = p.expand(c, [("arg", 0), ("arg", 1)])
            assert explicit(tree, ([0, 0, 1] * length)[:length]) == {("arg", j)}
        print(n, length, len(p.nodes), 3, sum(len(r) for row in rows for r in row),
              *next(iter(result.values())), j)


def oracle(binary):
    here = Path(__file__).resolve().parent
    inputs = [here / name for name in ("effects.yu", "sibling.yu", "branch.yu")]
    expected = ["ok\tok\teager=() -> [ask] int\tbranch=bool -> [ask] int",
                "inconsistent\tinconsistent", "inconsistent\tinconsistent"]
    # All 3^4 pairs of pairs, including disagreement.
    with TemporaryDirectory() as temp:
        p = Plan()
        slots = [p.node("arg", i) for i in (0, 1)]
        slots.append(p.node("leaf", 2))
        for a, b, c, d in product(range(3), repeat=4):
            arms = [p.pair(slots[i], slots[j]) for i, j in [(a, b), (c, d)]]
            root = p.node("choice", *arms)
            actuals = "x", "y", '"text"'
            expr = f"if flag: ({actuals[a]}, {actuals[b]}) else: ({actuals[c]}, {actuals[d]})"
            for i in (0, 1):
                origins = answer(p.compile([i])[root][0], 1)
                types = {("int", "bool", "str")[j] for _, j in origins}
                for ann in ("int", "bool", "str"):
                    path = Path(temp) / f"arm{len(inputs)}.yu"
                    path.write_text(f"my make flag x y = {expr}\n"
                                    f"our useit(flag: bool): {ann} = make(flag,1,true).{i}\n")
                    inputs.append(path)
                    expected.append(f"ok\tok\tuseit=bool -> {ann}" if types == {ann}
                                    else "inconsistent\tinconsistent")
        results = subprocess.check_output([binary, *inputs], text=True, timeout=60)
        for file, want, got in zip(inputs, expected, results.splitlines(), strict=True):
            assert got == want, (file.read_text(), want, got)
    print("Yuami", len(expected), "accepted", sum(x.startswith("ok") for x in expected),
          "inconsistent", expected.count("inconsistent\tinconsistent"))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        differential()
        scale()
    else:
        oracle(sys.argv[1])
