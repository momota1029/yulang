"""Couple default parameters, upper/lower demands and ordered element requests."""

import sys
from itertools import product
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)


def emit(group, i, text):
    (out / f"{group}{i:04d}.yu").write_text(text + "\n")


# The extra producer may lie on either side of the division and its
# cast. Some calls override the producer, others omit it.
for i, (fallback, body, arg, usage) in enumerate(
    product(
        ["1", "2.5", '"s"', "true", "4/2", "[1,2]"],
        [
            "x/2",
            "(x/2,d)",
            "x/d",
            "(d,d/2)",
            "if b: x/2 else: d",
            "(x<d, x/2)",
            "if b: (d,x/2) else: (x,d)",
            "x.map (\\v -> v/d)",
        ],
        ["3", "4.0", "false", "[1,2]"],
        [
            "say: 0",
            "say: calc(true) v",
            "say: calc {d: 3,} false v",
            "say: calc {d: v,} true v\nsay: calc(false) v",
        ],
    )
):
    emit("zcut", i, f"pub calc {{d={fallback}}} b x = {body}\nmy v = {arg}\n{usage}")

for i, (source, op, use, last) in enumerate(
    product(
        ["(0..<3)", "[0,1,2]", "[(1,2)]", "[[1,2],[3]]", "[false]", '"str"'],
        [
            "xs.map (\\i -> i)",
            "xs.map (\\i -> i/2)",
            "xs.map (\\i -> (i,i))",
            "xs.map (\\i -> i[0])",
            "xs.map (\\i -> (0..<3).fold 0 (\\s j -> s+i+j))",
        ],
        [
            "ys.fold 0 (\\a i -> a+i)",
            "(ys[0],ys[0])",
            "(ys[0], xs[0], ys[0])",
            "ys.map (\\i -> i[0])",
            "ys.fold 0 (\\a i -> a+i.1)",
        ],
        ["say: 0", "say: seq data", "say: seq [1,2]\nsay: seq data"],
    )
):
    emit(
        "zwave",
        i,
        f"pub seq xs =\n    my ys = {op}\n    {use}\nmy data = {source}\n{last}",
    )

for i, (a, b, first, last) in enumerate(
    product(
        ["[1,2]", "[1.5]", '["a"]', "[[true]]", "[(1,2)]", "(0..<3)"],
        ["[true]", "[0]", '["b"]', "[(0,1)]"],
        ["xs[0]", "xs[0].debug", "xs.map (\\x -> x)", "xs.fold 0 (\\u v -> u+v)"],
        [
            "(u,ys[0],u)",
            "(ys[0].debug,u,u.debug)",
            "(if f: u else: ys[0])",
            "(u,ys[0],xs[0])",
        ],
    )
):
    emit(
        "zname",
        i,
        f"pub name f xs ys =\n    my u = {first}\n    {last}\n"
        f"my a = {a}\nmy b = {b}\nsay: name true a b\nsay: name false b a",
    )
