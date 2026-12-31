"""Keep the existing 11 cases and add fixed-up-front versus sparse writes."""
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-loop-memory'))
from cases import cold, measure, inputs

original = 'bfs bound inline negative offset open pairs queue variable reply knapsack'.split()
sizes = [1, 16, 17, 256]


def extras():
    prefix = r"""my run () =
    my $xs = (0..<6889).map \_ -> (0-1)
    &xs[0] = 0
"""
    yield 'init', prefix + '    $xs[0]\nsay: run()\n', 0
    for n in sizes:
        body = f"""    my $s = 0
    for i in 0..<6889:
        if i == {n}: last
        &xs[i] = $xs[i]+i+1
        &s += $xs[i]
    $s+$xs[0]+$xs[{n}]
say: run()
"""
        yield 'writes' + str(n), prefix + body, 1 + n*(n-1)//2
    yield 'shared', prefix + """    my saved = $xs
    for i in 0..<6889:
        if i == 16: last
        &xs[i] = $xs[i]+i+1
    $xs[15]+saved[15]
say: run()
""", 14
    yield 'read', prefix + """    my $s = 0
    for i in 0..<6889:
        if i == 512: last
        if i < 5: &xs[i] = i
        &s += $xs[std::int::mod i 8]
    $s
say: run()
""", 64 * (1+2+3+4-3)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    mode, p = sys.argv[1], Path(sys.argv[2]).resolve()
    cold.cases = original + [name for name, _, _ in extras()]
    measure.cases = inputs
    if mode == 'prepare':
        for name, src, result in extras():
            (p / 'cases' / (name+'.yu')).write_text(src)
            (p / 'cases' / (name+'.out')).write_text(str(result)+'\n')
    elif mode == 'cold':
        cold.measure(p) if p.is_dir() else cold.report(p)
    elif mode == 'warm':
        measure.measure(p, mode) if p.is_dir() else measure.report(p)
    else:
        raise ValueError(mode)
