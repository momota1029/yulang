"""Generate dictionary programs, including aliases and non-specialized orders."""
from itertools import permutations
import json
from pathlib import Path
import random
import sys

def corpus():
    rng = random.Random(206)
    for typ, keys in [
        ("int", [-8, -1, 0, 1, 2, 5, 13, 43, 89]),
        ("int", [0, 1, 3, 1 << 65, -(1 << 69), -3, 1 << 70]),
        ("str", ["a", "a0", "A", "aa", "z", "", "a\u0308", "ä", "い", "🦕"]),
    ]:
        for order in ["a < b", "b < a", "a > b", "b > a"]:
            for i in range(6):
                count = 1 if i == 0 else 12 + 5 * i
                yield typ, order, rng.choices(keys, k=count), rng.sample(keys, 4)
    for xs in permutations([1, 2, 3, 4]):
        yield "int", "a < b", list(xs), [xs[0], 0, 3, xs[-1]]
    for order in ["std::int::mod a 5 < std::int::mod b 5", "a == b", "a < b + 1"]:
        yield "int", order, [4, 1, 6, 8, 33, 6, 2, 1], [1, 2, 6, 33]

def key(x):
    text = json.dumps(x, ensure_ascii=False)
    return "(" + text + ")" if text.startswith("-") else text

def program(typ, order, xs, probe):
    a, b, c, d = map(key, probe)
    items = ",".join(f"({key(x)},{i})" for i, x in enumerate(xs))
    return f"""use std::data::map::*
my cmp (a: {typ}) (b: {typ}) = {order}
my first = from_list cmp [{items}]
my write = insert first {a}
my second = write 101
my third = remove (insert second {b} 102) {c}
my fourth = insert (remove third {d}) {a} 103
say: to_list fourth
say: to_list first
say: to_list third
say: to_list second
say: get first {a}
say: get fourth {b}
say: get third {c}
say: get second {d}
say: contains first {c}
say: contains fourth {d}
say: size first
say: size second
say: size third
say: size fourth
"""

def main(root):
    root.mkdir()
    for i, case in enumerate(corpus()):
        (root / f"order-{i:03d}.yu").write_text(program(*case), encoding="utf-8")

if __name__ == "__main__":
    main(Path(sys.argv[1]))
