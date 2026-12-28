"""Cross-check Yuami binary64 display against Python's exact Decimal.from_float."""
from decimal import Decimal
import math
from pathlib import Path
from random import Random
import struct
import subprocess
import sys
import tempfile


def cases():
    rng = Random(20261229)
    for e in range(2048):
        seeds = [0, 1, (1 << 51) - 1, 1 << 51, (1 << 52) - 1]
        seeds.extend(rng.getrandbits(52) for _ in range(512 if 1010 <= e <= 1088 else 4))
        if 1010 <= e <= 1088:
            for tz in range(52):
                # All effective fractional lengths and adjacent values.
                odd = rng.getrandbits(52 - tz) | 1
                seeds.extend([odd << tz, (odd << tz) - 1])
        for f in seeds:
            bits = e << 52 | f
            yield bits
            yield bits | (1 << 63)


def reference(bits):
    x, = struct.unpack(">d", bits.to_bytes(8, "big"))
    if math.isnan(x):
        return "NaN"
    if not math.isfinite(x):
        return str(x)
    s = format(Decimal.from_float(x), "f")
    return s if "." in s else s + ".0"


def check(binary):
    with tempfile.TemporaryFile("w+") as inputs:
        for bits in cases():
            print(bits, file=inputs)
        inputs.seek(0)
        with subprocess.Popen([binary], stdin=inputs, stdout=subprocess.PIPE, text=True) as proc:
            n = 0
            for bits, line in zip(cases(), proc.stdout, strict=True):
                assert line.rstrip("\n") == reference(bits), (f"{bits:016x}", line, reference(bits))
                n += 1
            assert proc.wait() == 0
    print(n, "binary64 displays match Decimal.from_float")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
