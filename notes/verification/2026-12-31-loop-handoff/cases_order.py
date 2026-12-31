"""Existing cases and programs exercising read/write order in one iteration."""
import sys
from pathlib import Path

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-short-setup'))
from inputs import cold, measure, inputs, original, extras


def more():
    prefix = r"""my run () =
    my $xs = (0..<6889).map \_ -> (0-1)
    &xs[0] = 0
    my $s = 0
    for i in 0..<6889:
"""
    tail = '    $s+$xs[0]\nsay: run()\n'
    xs, total = [0] + [-1]*6888, 0
    for i in range(512):
        j, k = i % 5, i % 7
        before = xs[k]
        xs[j] += 2
        total += xs[k] - before
    yield 'snapshot', prefix + """        if i == 512: last
        my j = std::int::mod i 5
        my k = std::int::mod i 7
        my old = $xs
        &xs[j] = $xs[j]+2
        &s += $xs[k] - old[k]
""" + tail, total + xs[0]
    yield 'handoff', prefix + """        if i == 0:
            &xs[i] = 42
            last
        &s += $xs[i]
""" + tail, 42
    yield 'resume', r"""act out:
    our give: int -> int
my loop_over n =
    my $xs = (0..<6889).map \_ -> (0-1)
    my $s = 0
    for i in 0..<n:
        if i == 16: last
        if i < 5:
            &xs[i] = $xs[i]+i+1
            my delta = out::give $xs[i]
            &s += delta
        else: &s += $xs[i]
    $s+$xs[15]
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(loop_over 6889, 0)
""", 13
    yield 'paired', prefix + """        if i == 16: last
        &xs[i] = i
        &xs[i+1] = $xs[i]+2
        &s += $xs[i+1]
""" + tail, sum(i+2 for i in range(16))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    mode, p = sys.argv[1], Path(sys.argv[2]).resolve()
    cases = [*extras(), *more()]
    cold.cases = original + [name for name, _, _ in cases]
    measure.cases = inputs
    if mode == 'prepare':
        for name, src, result in cases:
            (p / 'cases' / (name+'.yu')).write_text(src)
            (p / 'cases' / (name+'.out')).write_text(str(result)+'\n')
    elif mode == 'cold':
        cold.measure(p) if p.is_dir() else cold.report(p)
    elif mode == 'warm':
        measure.measure(p, mode) if p.is_dir() else measure.report(p)
    else:
        raise ValueError(mode)
