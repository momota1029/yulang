"""Expected results for a shuffled column with interior zero weights.
Only these particular finite arrays are used. Round after each operation."""
from decimal import Decimal


def total(xs):
    s, c = 0.0, 0.0
    for x in xs:
        t = s + x
        e = (s-t)+x if abs(s) > abs(x) else (x-t)+s
        s, c = t, c+e
    return s+c


def scaled(xs):
    offsets = [x - xs[0] for x in xs]
    mean = total(offsets) / len(offsets)
    ds = [x-mean for x in offsets]
    s = max(map(abs, ds))
    return [d/s for d in ds], s


def answer(case):
    rows = range(200_000)
    xs = [0.25*((7919*i) % 16381)-1024.0 for i in rows]
    ws = [0.0625*((1601*i) % 8191) if i % 5 else 0.0 for i in rows]
    if case == "wvar":
        top = max(ws)
        ratios = [w/top for w in ws]
        denom = total(ratios)
        weights = [w/denom for w in ratios if w]
        zs, s = scaled([x for w, x in zip(ws, xs) if w])
        m = total(w*z for w, z in zip(weights, zs))
        v = total(w*((z-m)*(z-m)) for w, z in zip(weights, zs))
        return s*(s*v)
    zs, s = scaled(xs)
    if case == "variance":
        v = total(z*z for z in zs)/len(xs)
        return s*(s*v)
    assert case == "covariance"
    bs, t = scaled(ws)
    c = total(a*b for a, b in zip(zs, bs))/len(xs)
    return (c*s)*t if (s > t) == (abs(c) < 1.0) else (c*t)*s


def prepare(folder, case):
    ops = {"variance": "pvariance xs", "covariance": "pcovariance xs ws",
           "wvar": "weighted_pvariance ws xs"}
    src = folder / ("shuffle_" + case + ".yu")
    data = r"""use std::stats::*
my xs = (0..<200000).map: \i -> 0.25*std::int::mod(7919*i,16381)-1024.0
"""
    if case != "variance":
        data += r"""my ws = (0..<200000).map: \i -> if std::int::mod(i,5) == 0: 0.0 else: 0.0625*std::int::mod(1601*i,8191)
"""
    src.write_text(data + f"say 0\nmy p = {ops[case]}\nsay 1\nsay p\n")
    out = src.with_suffix(".out")
    out.write_text(f"0\n1\n{Decimal.from_float(answer(case)):f}\n")
    return src, out
