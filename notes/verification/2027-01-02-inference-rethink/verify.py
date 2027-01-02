"""Finite differential tests of the two composition laws and check_at."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from fusion import PARITY, expand, inverse, observe, project, selector, tower

PAIRS = list(product(range(2), repeat=2))


def choices():
    """All two-state pair transitions with conjunction, failure and no demands."""
    rows = [None] + [[edge for i, edge in enumerate(PAIRS) if mask & (1 << i)]
                     for mask in range(16)]
    return product(rows, repeat=2)


def tables():
    # Both arguments of a call may themselves be calls or pairs.
    terms, _, f, _, _ = tower(2)
    terms.extend([(0, 0), (1, 1), (2, 0, f), (f, 8, 9), (4, 10, 1), (11, 12)])
    inputs = [0, 1, *PAIRS]
    expanded = [(env, [expand(terms, i, env) for i in range(len(terms))])
                for env in product(inputs, repeat=2)]
    checks = 0
    for rules in choices():
        rows = inverse(terms, rules)
        for env, trees in expanded:
            facts = sum(1 << (2 * i + q) for i, q in PAIRS if observe(rules, q, env[i]))
            for table, tree in zip(rows, trees, strict=True):
                for q, need in enumerate(table):
                    assert (need is not None and need & ~facts == 0) == observe(rules, q, tree)
                    checks += 1
    print("inverse comparisons", checks)


def mixed():
    paths = [0, 1, *PAIRS]
    for outer, left, right in product(PAIRS, repeat=3):
        terms = [0, 1, outer, left, right, (2, 3, 4)]
        tree = expand(terms, 5, (0, 1))
        cut = selector(terms, paths)
        for g in range(2, len(paths)):
            j = cut(5, g)
            assert j == project(paths, g, tree)
            yield (outer, left, right), paths[g], j


def limits():
    # Same length but differently grouped. Both paths are valid.
    terms = [0, 1, (0, 1), (1, 0), (2, 2, 3), (4, 2, 3)]
    paths = [0, 1, (0, 1), (2, 0), (1, 0), (0, 4)]
    cut = selector(terms, paths)
    assert cut(5, 3) == 1 and cut(5, 5) is None
    assert project(paths, 5, expand(terms, 5, (0, 1))) == 1
    assert cut(4, 1) is None and cut(2, 2) is None
    # Two different observations on one formal cannot be replaced by either one.
    assert inverse([0, (0, 0)], PARITY)[1][0] == 3
    # A rejected observation on an unselected output is irrelevant.
    assert inverse([0, 1, (0, 1), (0, 1, 2)], [None])[3] == [2]


def scale():
    print("n depth distinct_subtrees terms paths rows cut_entries right mixed")
    for n in [0, 1, 2, 3, 4, 5, 6, 10, 20, 30, 60]:
        terms, paths, f, g, h = tower(n)
        cut = selector(terms, paths)
        a, b = cut(f, g), cut(f, h)
        assert (a, b) == ((1, 0) if n == 0 else (0, 1))
        assert inverse(terms, PARITY)[f] == [0b1001, 0b0110]
        depth = 1 << n
        if n <= 4:
            tree = expand(terms, f, (0, 1))
            assert (project(paths, g, tree), project(paths, h, tree)) == (a, b)
            assert observe(PARITY, 0, tree) and not observe(PARITY, 1, tree)
        print(n, depth, 2 * depth + 1, len(terms), len(paths), len(terms) * 2,
              cut.cache_info().misses, a, b)


def example(n, which, actuals="1 true", annotation="", reduced=False):
    terms, paths, f, r, h = tower(n)
    j = selector(terms, paths)(f, (r, h)[which])
    lines = ["my pair0 x y = (x, y)", "my take0 z = z.1", "my back0 z = z.0"]
    for i in range(1, n + 1):
        k = i - 1
        lines.extend([f"my pair{i} x y = pair{k}(pair{k} x y, pair{k} y x)",
                      f"my take{i} z = take{k}:take{k} z",
                      f"my back{i} z = take{k}:back{k} z"])
    body = "xy"[j] if reduced else f"{('take', 'back')[which]}{n}:pair{n} x y"
    lines.append(f"our route x y = {body}")
    lines.append(f"our result{annotation} = route {actuals}")
    return "\n".join(lines) + "\n", j


def programs(lo, hi, reduced):
    if lo == 0 and not reduced:
        for fields, (a, b), j in mixed():
            definitions = [f"my {name} x y = ({'xy'[l]}, {'xy'[r]})"
                           for name, (l, r) in zip(("outer", "left", "right"), fields)]
            lines = [*definitions, "my make x y = outer(left x y, right x y)",
                     f"my start z = z.{a}", f"my finish z = z.{b}",
                     "our route x y = finish:start:make x y", "our result = route 1 true"]
            yield "mixed", "\n".join(lines) + "\n", j, ("int", "bool")[j], ""
    for n in range(lo, hi + 1):
        for which, swap, ann in product(range(2), range(2), ["", ": int", ": bool"]):
            src, j = example(n, which, ("1 true", "true 1")[swap], ann, reduced)
            yield str(n), src, j, ("int", "bool")[j ^ swap], ann


def check(binary, lo, hi, reduced):
    cases = list(programs(lo, hi, reduced))
    with TemporaryDirectory() as d:
        paths = []
        for i, (_, src, *_) in enumerate(cases):
            path = Path(d) / f"query{i}.yu"
            path.write_text(src)
            paths.append(path)
        result = subprocess.run([binary, *paths], check=True, stdout=subprocess.PIPE,
                                text=True, timeout=50)
    stats = {}
    for case, line in zip(cases, result.stdout.splitlines(), strict=True):
        group, src, j, ty, ann = case
        counts = stats.setdefault(group, [0, 0, 0])
        if ann and ann != f": {ty}":
            assert line == "inconsistent\tinconsistent", (src, line)
            counts[2] += 1
        elif line == "ok\tok\troute=-\tresult=-":
            assert not reduced and group not in ("mixed", "0", "1", "2", "3"), src
            counts[1] += 1
        else:
            sig = ("'a -> any -> 'a", "any -> 'a -> 'a")[j]
            assert line == f"ok\tok\troute={sig}\tresult={ty}", (src, line)
            counts[0] += 1
    print("family types unavailable inconsistent")
    for name, counts in stats.items():
        print(name, *counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--oracle", type=Path)
    parser.add_argument("--levels", nargs=2, type=int, default=[0, 4])
    parser.add_argument("--reduced", action="store_true")
    args = parser.parse_args()
    if args.oracle:
        check(args.oracle.resolve(), *args.levels, args.reduced)
    else:
        limits()
        tables()
        print("selector comparisons", len(list(mixed())))
        scale()
