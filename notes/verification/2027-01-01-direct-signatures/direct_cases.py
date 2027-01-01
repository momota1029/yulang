"""Emit independent Yuami inputs for probe.rs --report."""

import sys
from pathlib import Path


PRELUDE = """our echo x = x
our first x y = x
our second x y = y
our choose b x y = if b: x else: y
our bit (x: bool) = x
our fmt (x: float) = x
our trace x = {say x; x}
"""

# Reopen the same projected function from different arms and consumers.
CHAIN = """our relay b x y = echo (project (echo b) (echo x) (echo y))
our twice b x y = relay b (relay false x y) (relay true y x)
"""

BODIES = {
    "compose": [
        "echo (second y (first x b))",
        "second (echo b) (echo y)",
        "choose (echo b) (echo x) (echo y)",
        "echo (if b: echo x else: y)",
        "if b: choose false y x else: choose true y x",
        "choose b (choose b x y) (choose b y x)",
    ],
    "guards": [
        "first x (bit b)",
        "first x (choose b y 1)",
        "second (choose b x y) (echo y)",
        "first (choose b x y) (bit b)",
        "first (bit b) (bit b)",
        "first (bit x) (choose x b y)",
        "first (echo x) (first (fmt y) (bit b))",
        "choose (bit b) (echo x) (echo x)",
    ],
    "lower": [
        "choose b (echo 1) x",
        "choose false x (echo 1.25)",
        "echo (if b: 1 else: 1.75)",
        "if b: echo 1.5 else: choose false x y",
        "echo (if b: true else: y)",
        "choose b (fmt x) (fmt y)",
        "first (fmt x) (echo y)",
    ],
    "boundary": [
        "first (echo x) (trace b)",
        "choose b (trace x) (echo y)",
        "echo (x, y)",
        "echo [x,y]",
    ],
}

USES = {
    "multi": [
        "say: (relay true 1 2, relay false true false)",
        'say: (twice false "abc" "def", relay true 4 5)',
        "say: (twice true (1,2) (3,4), relay false [1,2] [3,4])",
        "say: relay true echo echo 3",
        "my pick = relay false\nsay: (pick 2 3, pick 4 5)",
    ],
    "number": [
        "say: (relay true 1 2 + 3, relay false 4.5 5 + 1.5, relay false 7 8 + 2)",
        "say: (relay false 4.5 5 + 1.5, relay true 1 2 + 3, relay false 7 8 + 2)",
        "say: (project true 1 1.5, relay false 2.5 2, twice true 3 4)",
    ],
    "demand": [
        "say: if relay false true false: 1 else: 2",
        "say: relay 1 2 3",
        "say: relay true true 2 + 3",
        "say: bit (twice true 3 4)",
    ],
    "map": [
        "my p = [1,2].map (relay true 40)\nmy q = [3,4].map (relay false 12)\nsay: (p,q)",
        'my f = relay false\nmy p = [1,2].map (f 0)\nsay: (p, ["a","b"].map (relay true "x"))',
    ],
    "ref": [
        "my $s = 1\nmy p = relay true $s 3\n&s += 1\nsay: (p, $s, relay false $s 7)",
        "my $s = 5\n&s += relay true 1 2\nsay: [3,4].map (relay false $s)",
    ],
}

# A discarded argument still has to type-check, even when project is unused.
BAD = [
    "first (echo x) (bit 1)",
    'first x (choose "no" y 1)',
    "second (bit (echo 42)) y",
    "choose false (bit 1) y",
    "first (bit b) (fmt true)",
]


def cases():
    for group, bodies in BODIES.items():
        for i, rhs in enumerate(bodies):
            defs = PRELUDE + f"our project b x y = {rhs}\n" + CHAIN
            for mode, uses in USES.items():
                for j, use in enumerate(uses):
                    yield f"direct-{group}-{i:02}-{mode}-{j}", defs + use + "\n"
    for i, rhs in enumerate(BAD):
        defs = PRELUDE + f"our project b x y = {rhs}\n"
        yield f"direct-invalid-{i}-unused", defs + "say 0\n"
        yield f"direct-invalid-{i}-called", defs + CHAIN + "say: relay false 2 3\n"


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    seen = set()
    for name, src in cases():
        assert src not in seen, name
        seen.add(src)
        (out / f"{name}.yu").write_text(src, encoding="utf-8")
