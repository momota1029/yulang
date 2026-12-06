#!/usr/bin/env python3
"""Generate independent expected byte cuts while constructing fixtures.

These are model controls, not a Rust grammar dataset. Each positive source
is built from explicit chunks with known owners and no input numeric hints
are passed to the Lean checker.
"""
from random import Random
from sys import argv
from pathlib import Path

rng = Random(668)
path = Path(argv[1])
preforms = [
    "",
    "mod winner;\n",
    'my previous = "猫"\n',
    "// false ). = ( β\nmy previous = true\n",
    "/* pre /* center */ end */\n",
]
simple = ["a", "state", "there?", "get!", "_typed", "if", "0", "19", "3_4",
          "0xA_F", "0b10_1", "0O7_2"]
qs = ['"雪)."', '"a= (suffix"', '"β /* */ ( )."', '""', '"α\' ) tokens"']
body = [" text ). ", ' 雪" = ( ', " β .if (counter) ", " unbalanced [ { ( "]


def block(depth):
    if not depth:
        return "/*" + rng.choice(body) + "*/"
    return "/*" + rng.choice(body) + block(depth - 1) + rng.choice(body) + "*/"


def positive(k):
    src = bytearray()
    zones = []
    def emit(s):
        src.extend(s.encode())
    def opaque(kind, value):
        i = len(src)
        emit(value)
        zones.append((kind, i, len(src)))
    emit(rng.choice(preforms))
    low = len(src)
    emit(rng.choice(["my x=", "my  x = ", "my\tx  =\t "]))
    emit(rng.choice(["", " ", "\t", " \t "]))
    r0 = len(src)
    emit("(r ")
    for _ in range(rng.randrange(1, 14)):
        if rng.randrange(2):
            opaque("q", rng.choice(qs))
        else:
            opaque("b", block(rng.randrange(5)))
        emit(rng.choice([" ", "\t", "  "]))
    emit(")")
    r1 = len(src)
    emit("." + rng.choice(simple))
    f1 = len(src)
    emit(rng.choice([" ", "\t", " \t "]))
    a0 = len(src)
    emit("(a)")
    high = len(src)
    emit("\n")
    nums = [low, r0, r1, f1, a0, high]
    annotation = ",".join(f"{kind}:{lo}:{hi}" for kind, lo, hi in zones)
    return "\t".join([str(k), src.hex(), ",".join(map(str, nums)), annotation])


def negative(k):
    prefix = rng.choice(preforms)
    positive_name = rng.choice(simple)
    texts = [
        f"my x = (r {block(2)} /* closed-inner /* x */).{positive_name} (a)\n",
        f"my x = (r {block(1)}).{positive_name} (a) // completely unsupported\n",
        f"my x = (r {block(1)}).42name (a)\n",
        f"my x = (r {block(1)}).0b2 (a)\n",
        f"my x = (r {block(1)}).name?! (a)\n",
        f"my x = (r {block(1)} ).f (b).{positive_name} (a)\n",
        f"my x = (r {block(1)} \" ). {positive_name} (a)\n",
        f"my x = (r {block(1)} ].{positive_name} (a)\n",
    ]
    src = (prefix + texts[k % len(texts)]).encode()
    return "\t".join([str(k), src.hex(), "none", "none"])


with path.open("w", encoding="ascii", newline="\n") as out:
    for i in range(4096):
        print(positive(i), file=out)
    for i in range(4096, 4608):
        print(negative(i), file=out)
