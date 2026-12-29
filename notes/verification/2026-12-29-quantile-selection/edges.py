"""Check sign-sensitive type-7 quantiles against independent stable sorts."""
from pathlib import Path
import sys

P = [0.0, 0.015625, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875, 0.984375, 1.0]


def quantile(ordered, p):
    h = (len(ordered)-1)*p
    i = int(h)
    t = h-i
    a = ordered[i]
    if t == 0.0:
        return a
    b = ordered[i+1]
    return (1-t)*a+t*b if a < 0 < b else a+t*(b-a)


def check(folder, name, build, xs):
    ordered = sorted(xs)
    result = [quantile(ordered, p) for p in P]
    source = rf"""use std::stats::*
{build}
my ps = {P}
say: ps.map: \p -> quantile p xs
say: quantiles ps xs
say: median xs
say xs
"""
    (folder / f"{name}.yu").write_text(source)
    (folder / f"{name}.out").write_text(
        f"{result}\n{result}\n{result[len(P)//2]}\n{xs}\n")


def cases(folder):
    folder.mkdir(exist_ok=True)
    for n in (127, 2047, 2048, 2049, 4095, 4096, 4097, 65535, 65536, 65537):
        def run(tag, expr, xs):
            check(folder, f"{tag}-{n}", rf"my xs = (0..<{n}).map: \i -> {expr}", xs)

        for q in (13, 1048573):
            run(f"mod{q}", f"((builtin::int_mod (i*i*313+17*i) {q})-448)*0.25",
                [((i*i*313+17*i)%q-448)*0.25 for i in range(n)])
        run("peak", f"(if i < {n//2}: i else: {n-1}-i)*0.5",
            [min(i, n-1-i)*0.5 for i in range(n)])
        run("descending", f"({n}-i)*0.25", [(n-i)*0.25 for i in range(n)])
        for start in (0, 4, 8):
            def value(i):
                k = (i*i*13+19*i)%17
                if k < start:
                    return float(k-start)
                if k <= start + 8:
                    return -0.0 if i % 2 else 0.0
                return float(k-start-8)

            run(f"zeros{start}",
                f"""if builtin::int_mod (i*i*13+19*i) 17 < {start}:
    1.0*((builtin::int_mod (i*i*13+19*i) 17)-{start})
else if builtin::int_mod (i*i*13+19*i) 17 < {start+9}:
    if builtin::int_mod i 2 == 0: 0.0 else: -0.0
else: 1.0*((builtin::int_mod (i*i*13+19*i) 17)-{start+8})""", [value(i) for i in range(n)])

    # Give the first two sampled positions the next smallest values. At
    # each visit to the right, two more original positions disappear.
    n = 4096
    active = list(range(n))
    xs = [1.0*((i*i*313+17*i)%1048573) for i in active]
    body = [rf"my $data = (0..<{n}).map: \i -> 1.0*(builtin::int_mod (i*i*313+17*i) 1048573)"]
    for r in range(10):
        step = len(active)//4
        ids = [active[step], active[2*step]]
        for j, i in enumerate(ids):
            xs[i] = -100.0+2*r+j
            body.append(f"&data[{i}] = {xs[i]}")
        active = [i for i in active if i not in ids]
    body.append("my xs = $data")
    check(folder, "budget", "\n".join(body), xs)


if __name__ == "__main__":
    cases(Path(sys.argv[1]))
