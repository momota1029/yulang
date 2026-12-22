"""Regenerate the normal quantile coefficients using mpmath (offline)."""

import argparse
from functools import lru_cache
from pathlib import Path

import mpmath as mp

SOURCE = Path("lib/std/stats/special.yu")


@lru_cache(None)
def central(z):
    a = mp.sqrt((z + 1) / 32)
    return mp.sqrt(2) * mp.erfinv(2 * a) / a if a else mp.sqrt(2 * mp.pi)


@lru_cache(None)
def scaled_tail(r):
    # Solve erfc(y) = 2 exp(-t²) on the log scale. This also works for
    # probabilities too small to distinguish 1 - 2p from 1 at 65 digits.
    t = 1 / r
    target = mp.log(2) - t * t
    y = t - mp.log(2 * t * mp.sqrt(mp.pi)) / (2 * t)
    for _ in range(9):
        e = mp.erfc(y)
        y += (mp.log(e) - target) * mp.sqrt(mp.pi) * e * mp.exp(y * y) / 2
    if abs(mp.log(mp.erfc(y)) - target) > mp.mpf("1e-50"):
        raise ArithmeticError("inaccurate Gaussian tail at interpolation node")
    return mp.sqrt(2) * y * r


def generate():
    pieces = []
    # Each tuple supplies the shift and multiplier for z = scale*r - shift.
    for name, shift, scale, width, n in [
        ("center", 0, 1, 1, 16),
        ("body", 2.5, 4, 1, 24),
        ("tail", 2, 8, 1, 24),
        ("far", 1.25, 16, 0.75, 28),
    ]:

        def value(z, offset=shift, factor=scale):
            return scaled_tail((z + offset) / factor)

        func = central if name == "center" else value
        cs = mp.chebyfit(func, [-width, width], n)
        values = [repr(float(c)) for c in cs]
        lines = [", ".join(values[i : i + 3]) for i in range(0, n, 3)]
        pieces.append(f"my score_{name} = [\n    " + ",\n    ".join(lines) + "\n]")
    return "\n\n".join(pieces)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the checked-in coefficients")
    with mp.workdps(65):
        source = generate()
    if parser.parse_args().check:
        if source not in SOURCE.read_text(encoding="utf-8"):
            raise SystemExit(f"coefficient mismatch in {SOURCE}")
    else:
        print(source)
