"""Add cases with several stores and reads of an intermediate version."""
import sys
from pathlib import Path

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-loop-handoff'))
from cases_order import cold, measure, inputs, original, extras, more


def multi():
    prefix = r"""my run () =
    my $xs = (0..<6889).map \_ -> (0-1)
    &xs[0] = 0
    my $s = 0
"""
    tail = '    $s+$xs[0]\nsay: run()\n'
    xs, total = [0] + [-1]*6888, 0
    for i in range(4096):
        j, k = i % 5, i % 7
        before = xs[k]
        xs[j] += 2
        middle = xs[j]
        xs[k] = xs[j] + 1
        total += xs[j] - middle + xs[k] - before
    yield 'overlap', prefix + """    for i in 0..<4096:
        my j = std::int::mod i 5
        my k = std::int::mod i 7
        my before = $xs
        &xs[j] = $xs[j]+2
        my middle = $xs
        &xs[k] = $xs[j]+1
        &s += $xs[j]-middle[j]+$xs[k]-before[k]
""" + tail, total + xs[0]

    xs, total = [0] + [-1]*6888, 0
    ys = xs.copy()
    for i in range(4096):
        j = i % 127
        x = xs[j]
        xs[j] = ys[j]+1
        ys[j] = x+2
        total += xs[j]-ys[j]
    yield 'dual', prefix + """    my $ys = $xs
    for i in 0..<4096:
        my j = std::int::mod i 127
        my old = $xs
        &xs[j] = $ys[j]+1
        &ys[j] = old[j]+2
        &s += $xs[j]-$ys[j]
    $s+$xs[0]+$ys[0]
say: run()
""", total + xs[0] + ys[0]

    xs, total = [0] + [-1]*6888, 0
    for i in range(4096):
        xs[i] = i
        xs[i+1] = xs[i]+2
        xs[i+2] = xs[i+1]+3
        xs[i+3] = xs[i+2]+4
        total += xs[i+3]
    yield 'four', prefix + """    for i in 0..<4096:
        &xs[i] = i
        &xs[i+1] = $xs[i]+2
        &xs[i+2] = $xs[i+1]+3
        &xs[i+3] = $xs[i+2]+4
        &s += $xs[i+3]
""" + tail, total + xs[0]
    yield 'suspend', r"""act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10) + choose (k 20)
    x -> x
say: choose:
    my $xs = (0..<1024).map \_ -> (1-1)
    my $n = 0
    for i in 0..<16:
        &xs[0] = $xs[0]+1
        my middle = $xs
        &xs[0] = $xs[0]+2
        if i == 2: &n = ask::get () + middle[0]
    $xs[0]+$n
""", (48+7)*2+30


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    mode, p = sys.argv[1], Path(sys.argv[2]).resolve()
    cases = [*extras(), *more(), *multi()]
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
