"""Separate a fresh VM, repeated use of one site and pressure on the site limit."""
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-loop-handoff'))
from cases_order import cold, inputs, measure


def programs():
    for name, sites, calls in (('one', 1, 1), ('again', 1, 256),
                               ('four', 4, 64), ('twelve', 12, 22)):
        def producer(k):
            return f"""my add{k} (x:int) =
    my $xs = (0..<2048).map \\_ -> (1-1)
    &xs[0] = x
    my original = $xs
    my $s = {k}
    for i in 0..<8:
        &xs[i] = $xs[i]+i
        &s += $xs[i]
    $s+original[0]
"""
        body = ''.join(producer(k) for k in range(sites))
        if calls == 1:
            body += 'say: add0 0\n'
        else:
            body += f'my $total = 0\nfor j in 0..<{calls}:\n'
            body += ''.join(f'    &total += add{k} j\n' for k in range(sites))
            body += 'say $total\n'
        yield name, body, sum(28+2*j+k for j in range(calls) for k in range(sites))

    yield 'changing', r"""my read xs limit =
    my $n = 0
    for i in 0..<512:
        if i == limit: last
        &n += xs[i]
    $n
my $total = 0
for i in 0..<128:
    &total += read [i, 7, 8, 9] (builtin::int_mod i 5)
say $total
""", sum(sum([i, 7, 8, 9][:i % 5]) for i in range(128))


if __name__ == '__main__':
    mode, path = sys.argv[1], Path(sys.argv[2]).resolve()
    if not __debug__:
        raise ValueError('enable assertions')
    if mode == 'prepare':
        folder = path / 'cases'
        folder.mkdir(parents=True)
        for name, src, answer in programs():
            (folder / (name+'.yu')).write_text(src)
            (folder / (name+'.out')).write_text(str(answer)+'\n')
    elif mode == 'warm':
        cold.cases = [name for name, _, _ in programs()]
        measure.cases = inputs
        measure.measure(path, mode) if path.is_dir() else measure.report(path)
