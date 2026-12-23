"""Compare both fields of an external fold and a scalar fold with ordered binary64."""
import ast
import operator
from pathlib import Path
import runpy
import struct
import sys
import tempfile

PREVIOUS = Path(__file__).resolve().parents[1] / "2026-12-23-numeric-traversals/equivalence.py"
run = runpy.run_path(str(PREVIOUS))["run"]

MODULE = r"""my sized (x:float) = if x < 0.0: -x else: x
pub report (s0:float) (c0:float) (xs:list float) (ys:list float) =
    my combine (s,c) i =
        my x = (xs[i]@ys[i])
        my t = s+x
        my e = if sized s > sized x: (s-t)+x else: (x-t)+s
        (t,c+e)
    my n = builtin::length xs
    my (s,c) = (0..<n).fold (s0,c0) combine
    my t = (0..<n).fold s0: \a i -> a+(xs[i]@ys[i])
    (s,c,t)
"""
LENGTHS = (0, 1, 127, 128, 129, 255, 256, 257, 1025, 35011)


def inputs(op):
    cases = [
        ("1.0/(i+1.0)", "1.0+0.0625*i", 1.25,
         lambda i: (1.0/(i+1.0), 1.0+0.0625*i)),
        ("1.0/(i-333.5)", "i-512.25", -1.25,
         lambda i: (1.0/(i-333.5), i-512.25)),
        ("0.1250000000000001", "if i<2048: 1.0 else: -1.0", 1.5000000000000002,
         lambda i: (0.1250000000000001, 1.0 if i < 2048 else -1.0)),
    ]
    if op != "/":
        cases.append(("1.0/(i+1.0)", "if i<256: 0.0 else: 1.0+0.0625*i", 0.0,
                      lambda i: (1.0/(i+1.0), 0.0 if i < 256 else 1.0+0.0625*i)))
    formula = {"*": operator.mul, "+": operator.add, "-": operator.sub, "/": operator.truediv}
    source = ["use mod ordered::*"]
    expected = []
    for index, (x, y, seed, make) in enumerate(cases):
        source.append(fr"""my sample{index} n =
    my xs = (0..<n).map: \i -> {x}
    my ys = (0..<n).map: \i -> {y}
    say: report ({seed}) 0.0 xs ys""")
        s, c = seed, 0.0
        start = 0
        for end in LENGTHS:
            source.append(f"sample{index} {end}")
            for i in range(start, end):
                v = formula[op](*make(i))
                t = s+v
                c += (s-t)+v if abs(s) > abs(v) else (v-t)+s
                s = t
            expected.append((s, c, s))
            start = end
    return "\n".join(source)+"\n", expected


def main(binaries, folder):
    module = folder / "ordered.yu"
    entry = folder / "test.yu"
    home = folder / "cache"
    home.mkdir(mode=0o700)
    for op in ("*", "+", "-", "/", "*"):
        source, expected = inputs(op)
        module.write_text(MODULE.replace("@", op), encoding="utf-8")
        entry.write_text(source, encoding="utf-8")
        baseline = run(binaries[0], entry, None)
        rc, out, err = baseline
        if rc or err:
            raise ValueError(f"{op} baseline {rc} {err[:400]!r}")
        for i, (line, want) in enumerate(zip(out.splitlines(), expected, strict=True)):
            got = ast.literal_eval(line.decode())
            if struct.pack(">ddd", *got) != struct.pack(">ddd", *want):
                raise ValueError((op, i, got, want))
        for binary in binaries:
            for cache in (None, home, home):
                if run(binary, entry, None, home=cache) != baseline:
                    raise ValueError(f"{op} differs in {binary} (cache {cache})")
        print(op, len(expected), "tuples", len(out), "bytes", flush=True)
    if not any((home / "yulang/checked").glob("*.yuc")):
        raise ValueError("no saved image")
    for extra, message in [
        ('pub unused x = absent_entry x', b'absent_entry'),
        ('my broken(x: int): int = "not a number"', b'type mismatch'),
    ]:
        module.write_text(MODULE.replace("@", "*") + extra + "\n", encoding="utf-8")
        baseline = run(binaries[0], entry, None)
        rc, out, err = baseline
        if rc <= 0 or out or message not in err:
            raise ValueError(baseline)
        for binary in binaries:
            if run(binary, entry, None, home=home) != baseline:
                raise ValueError(f"stale diagnostic in {binary}")
        print(message, len(err), "bytes", flush=True)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("usage: ordered.py OLD_YULANG [NEW_YULANG JIT_YULANG]")
    with tempfile.TemporaryDirectory() as work:
        main(sys.argv[1:], Path(work))
