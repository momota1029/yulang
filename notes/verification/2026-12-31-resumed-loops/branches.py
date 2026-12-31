"""Reuse the ordered-stores harness and vary the distance between requests."""
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-loop-handoff'))
from cases_order import cold, measure, inputs


def programs(folder=None):
    original = (folder / 'twice2.yu').read_text() if folder else ''
    for at in (0, 2, 2000):
        yield 'twice'+str(at), original.replace('i == 2:', f'i == {at}:'), 2*(2048*3 + at*3+1)+30
    body = original.replace('&n = ask', '&n += ask')
    for at in (3, 1024):
        src = body.replace('    $xs[0]+$n', f'''        if i == {at}: &n += ask::get () + middle[0]
    $xs[0]+$n''')
        yield 'split'+str(at), src, 4*(2048*3 + 7 + at*3+1)+120
    single = body.replace(' + choose (k 20)', '')
    for period in (1, 2, 64):
        test = f'builtin::int_mod i {period} == 0'
        yield 'every'+str(period), single.replace('i == 2', test), (
            2048*3 + sum(11+3*i for i in range(0, 2048, period)))


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('enable assertions')
    root = Path(sys.argv[1]).resolve()
    if sys.argv[2:] == ['fresh']:
        cold.cases = [name for name, _, _ in programs()]
        cold.measure(root) if root.is_dir() else cold.report(root)
    elif root.is_dir():
        folder = root / 'cases'
        jobs = list(programs(folder))
        if len(sys.argv) == 3:
            for name, src, result in jobs:
                (folder / (name+'.yu')).write_text(src)
                (folder / (name+'.out')).write_text(str(result)+'\n')
        else:
            cold.cases = [name for name, _, _ in jobs]
            measure.cases = inputs
            measure.measure(root, 'warm')
    else:
        measure.report(root)
