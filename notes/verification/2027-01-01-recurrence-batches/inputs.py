"""Counted simultaneous updates. Compute answers by stepping Python integers."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()


def case(name, body, call, steps, answer, size=128):
    effect = name.startswith("eff")
    head = "act ask:\n    our get: int -> int\n" if effect else ""
    expr = f"catch (ask::get i * 2 + 1):\n    ask::get x, k -> {call}\n    v -> v * 100" if effect else call
    code = f"{head}{body}\nmy one i = {expr}\nsay: (0..<{size}).fold 0: \\s i -> s + one i\n"
    total = sum(2*answer(i, steps)+1 if effect else answer(i, steps) for i in range(size))
    (out / f"b_{name}.yu").write_text(code)
    (out / f"b_{name}.out").write_text(f"{total}\n")


def twice(a, n):
    b = 5
    for j in range(n, 0, -1):
        a, b = a+j, b+a
    return b


def three(a, n):
    b, c = 5, 7
    for j in range(n, 0, -1):
        a, b, c = a+j, b+a, c-b
    return c


def weight(a, n):
    b = 5
    for j in range(n, 0, -1):
        a, b = a-3, b+2*a-j
    return b


for n in (64, 4096):
    case(f"plain_double{n}",
         "my walk n a b = if n == 0: b else: walk (n-1) (a+n) (b+a)",
         f"walk {n} i 5", n, twice, 256)
case("plain_three",
     "my walk n a b c = if n > 0: walk (n-1) (a+n) (b+a) (c-b) else: c",
     "walk 2048 i 5 7", 2048, three)
case("plain_weight",
     "my walk a b n = if n == 0: b else: walk (a-3) (b+2*a-n) (n-1)",
     "walk i 5 2048", 2048, weight)
case("plain_up",
     "my walk a j b = if j < 2048: walk (a+2048-j) (j+1) (b+a) else: b",
     "walk i 0 5", 2048, twice)
for n in (8, 64):
    case(f"eff_double{n}",
         "my walk n k a b = if n == 0: k b else: walk (n-1) k (a+n) (b+a)",
         f"walk {n} k x 5", n, twice, 512)
case("eff_three",
     "my walk n a b k c = if n > 0: walk (n-1) (a+n) (b+a) k (c-b) else: k c",
     "walk 64 x 5 k 7", 64, three, 512)
case("eff_weight",
     "my walk k a b n = if n == 0: k b else: walk k (a-3) (b+2*a-n) (n-1)",
     "walk k x 5 64", 64, weight, 512)

pair = """my ping n k a b = if n == 0: k b else: pong (a+n) (b+a) (n-1) k
my pong a b n k = if n == 0: k (b+10) else: ping (n-1) k (a+n) (b+a)"""
for n in (8, 48, 49):
    case(f"eff_mutual{n}", pair, f"ping {n} k x 5", n,
         lambda i, j: twice(i, j) + (10 if j % 2 else 0))
