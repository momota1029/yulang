"""Check both arms, resumed counts and overflow at the short-circuit boundary."""
from itertools import product
from operator import lt, gt, eq
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-dense-requests'))
import versions


def programs():
    compares = (('lt', '<', lt), ('gt', '>', gt), ('eq', '==', eq))
    for (xname, sx, xcmp), (yname, sy, ycmp), op, outer, initial in product(
            compares, compares, ('and', 'or'), ('and', 'or'), (0, 9223372036854775799)):
        name = f'{xname}_{op}_{yname}_{outer}_{initial}'
        src = f"""act out:
    our give: int -> int
my run n =
    my $s = {initial}
    my $c = 0
    for i in 0..<n:
        if i == 80: last
        my x = std::int::mod i 9
        my y = std::int::div i 9
        if (x {sx} 4 {op} y {sy} 3) {outer} x < 6:
            &s += out::give i
            &c += 1
        else: &s += x
    ($s,$c)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+s), s+1)
    (a,b) -> (a,b,s)
say: total(run 131, 2)
"""
        s, count = initial, 0
        for i in range(80):
            x, y = i % 9, i // 9
            a, b = xcmp(x, 4), ycmp(y, 3)
            inner = (a and b) if op == 'and' else (a or b)
            keep = (inner and x < 6) if outer == 'and' else (inner or x < 6)
            if keep:
                s += i + count + 2
                count += 1
            else:
                s += x
        yield name, src, (s, count, count+2)


if __name__ == '__main__':
    folder = Path(sys.argv[1]) / 'guards'
    folder.mkdir()
    versions.programs = programs
    versions.check(folder, sys.argv[2])
