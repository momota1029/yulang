"""Check reduced numerators and denominators against Python's Fraction."""
from fractions import Fraction
from pathlib import Path
from random import Random
import sys

out = Path(sys.argv[1])
out.mkdir()
rng = Random(235)

def emit(name, rows):
    a = []
    b = []
    for expr, expected in rows:
        a.append("say: " + expr + "\n")
        b.append(f"{expected.numerator}/{expected.denominator}\n")
    (out / (name + ".yu")).write_text("".join(a))
    (out / (name + ".out")).write_text("".join(b))

def rational(n, d):
    return f"(({n})/({d}))"

for i, bits in enumerate([2, 8, 31, 32, 33, 63, 64, 65, 127, 521, 1024]):
    rows = []
    for k in range(12):
        g = (1 << (bits // 2)) + 1 if k % 3 else 1
        a = rng.randrange(-(1 << bits), (1 << bits))
        b = g * rng.choice([-1, 1]) * (rng.getrandbits(bits) + 1)
        c = rng.randrange(-511, 512)
        d = g * rng.choice([-1, 1]) * (rng.getrandbits([4, 32, bits][k % 3]) + 1)
        if k == 1:
            c, d = -a, b
        if k == 2:
            d = -b
        if k == 3:
            c = 0
        if k == 4:
            d = (1 << 32) - 1
        x = Fraction(a, b)
        y = Fraction(c, d)
        u, v = rational(a, b), rational(c, d)
        rows.extend([(f"{u} + {v}", x+y), (f"{v} - {u}", y-x)])
    emit("pairs-" + str(i), rows)
for n in [0, 1, 2, 7, 64, 299, 300, 600, 1400]:
    values = [Fraction(1, i) for i in range(1, n+1)]
    rows = []
    for op, f in [("+", sum(values, Fraction())), ("-", -sum(values, Fraction()))]:
        rows.append((rf"(1..{n}).fold 0/1 \s i -> s {op} 1/i", f))
    emit(f"sum-{n}", rows)
emit("large", [
    ("1/7 + 3", Fraction(22, 7)),
    ("(0-4) - 1/5", Fraction(-21, 5)),
    ("(9223372036854775808/3) + (1/6)", Fraction(18446744073709551617, 6))
])
print(len(list(out.glob("*.yu"))), sum(len(p.read_text().splitlines()) for p in out.glob("*.out")))
