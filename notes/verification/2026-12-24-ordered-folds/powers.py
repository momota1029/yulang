"""Vary both initial components and the magnitude of two independent columns."""
import ast
import math
from pathlib import Path
import struct
import sys
import tempfile
import ordered

COLS = r"""
my sample (n:int) (s:float) (c:float) (u:float) (offset:int) =
    my a = (0..<n).map: \i -> (std::int::mod(7919*i,8191)-offset)*u
    my b = (0..<n).map: \i -> (1.0+std::int::mod(1601*i,16381))/16383.0
    say: report s c a b
"""


def cases():
    for e in (-949, -934, -888, -512, -110, -1, 0, 1, 99, 512, 888, 1022):
        for sign in (1.0, -1.0):
            u = math.ldexp(sign, e-24)
            for i, low in enumerate((0.0, -0.0, 2.0**-54, -(2.0**-66), 2.0**-89, -(2.0**-94))):
                high = sign * (1.5, 1.875, 1.0625)[i % 3]
                for j, offset in enumerate((0, 4100, 8192)):
                    n = (127, 128, 129, 257, 896, 2051)[(i + 2*j) % 6]
                    yield n, math.ldexp(high, e), math.ldexp(low, e), u, offset


def expected(n, s, c, u, offset):
    for i in range(n):
        a = ((7919*i) % 8191 - offset)*u
        b = (1.0 + (1601*i) % 16381)/16383.0
        x = a*b
        t = s+x
        c += (s-t)+x if abs(s) > abs(x) else (x-t)+s
        s = t
    return s, c, s


def compare(folder, binaries):
    rows = list(cases())
    (folder / "ordered.yu").write_text(ordered.MODULE.replace("@", "*"))
    entry = folder / "check.yu"
    source = ["use mod ordered::*", COLS]
    for n, s, c, u, offset in rows:
        source.append(f"sample {n} ({s!r}) ({c!r}) ({u!r}) {offset}")
    entry.write_text("\n".join(source) + "\n")
    reference = None
    for exe in binaries:
        rc, out, err = ordered.run(exe, entry, None)
        if rc or err:
            raise RuntimeError((exe, rc, err[:500]))
        if reference is not None and reference != out:
            raise RuntimeError(f"output changed in {exe}")
        reference = out
    for row, line in zip(rows, reference.splitlines(), strict=True):
        actual = ast.literal_eval(line.decode())
        answer = expected(*row)
        if struct.pack(">ddd", *actual) != struct.pack(">ddd", *answer):
            raise AssertionError((row, actual, answer))
    print(len(rows), "triples,", sum(t[0] for t in rows), "terms,", len(reference), "bytes")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("usage: powers.py OLD_YULANG [NEW_YULANG JIT_YULANG]")
    with tempfile.TemporaryDirectory() as folder:
        compare(Path(folder), sys.argv[1:])
