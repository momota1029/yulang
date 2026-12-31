"""Vary the first send while keeping the number of writes fixed."""
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-loop-handoff'))
from cases_order import cold, measure, inputs, more


def variants():
    src = next(src for k, src, _ in more() if k == 'resume')
    before, _, _ = src.partition('        if i == 16:')
    after = src[src.index('my total('):].replace('6889', '2048')
    for at in (0, 2, 2000):
        yield 'once'+str(at), before + f"""        &xs[0] = $xs[0]+1
        &xs[1] = $xs[0]+2
        if i == {at}:
            my delta = out::give $xs[1]
            &s += delta
        else: &s += $xs[1]
    $s+$xs[0]
""" + after, 2048*2051//2 + 1 + at+2 + 2047
    for at in (2, 2000):
        src = (root / 'cases' / 'suspend.yu').read_text()
        yield 'twice'+str(at), src.replace('0..<16:', '0..<2048:').replace('i == 2:', f'i == {at}:'), (2048*3 + at*3+1)*2 + 30


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('enable assertions')
    root = Path(sys.argv[1]).resolve()
    if root.is_dir():
        cases = list(variants())
        if len(sys.argv) == 3:
            for name, source, result in cases:
                (root / 'cases' / (name+'.yu')).write_text(source)
                (root / 'cases' / (name+'.out')).write_text(str(result)+'\n')
        else:
            cold.cases = [name for name, _, _ in cases]
            measure.cases = inputs
            measure.measure(root, 'warm')
    else:
        measure.report(root)
