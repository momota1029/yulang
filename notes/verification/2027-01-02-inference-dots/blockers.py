"""Join the dev branch trace only after matching its structural events to release."""
from collections import defaultdict
import csv
from pathlib import Path
import sys

root, data = map(Path, sys.argv[1:])
phases = iter(('initial', 'warm'))


def canonical(line):
    if line.startswith('DONE '):
        return 'DONE'
    return line.rstrip()


def release(phase):
    for line in (root / phase).open():
        if line.startswith("CASE 1 "):
            break
        yield canonical(line)


def save(phase, gates):
    with (data / phase / 'pairs.csv').open() as f:
        pairs = list(csv.DictReader(f))
    with (root / (phase + '-gates.csv')).open('w') as f:
        out = csv.writer(f, lineterminator='\n')
        out.writerow(['case', 'first', 'p', 'q'])
        for row in pairs:
            def marks(side):
                events = gates[row['case'], int(row[side])]
                return '+'.join(events) or '-'
            out.writerow([row['case'], row['first'], marks('first'), marks('second')])


phase = None
for line in (root / 'gates.events').open():
    op, *d = line.split()
    if op == 'PASS':
        if phase:
            assert not next(expected, None)
            save(phase, gates)
        phase = next(phases)
        gates = defaultdict(list)
        expected = release(phase)
        continue
    if op == 'GATE':
        if 'solve' in stack:
            region = next((s for s in reversed(stack) if s in ('cut', 'continuation')), 'other')
            gates[case, solve].append(region + '/' + d[0])
        continue
    want = next(expected)
    if canonical(line) != want:
        assert op == 'SOLVE'
        a, b = want.split(' /'), line.rstrip().split(' /')
        assert a[0] == b[0] and sorted(a[1].split(',')) == sorted(b[1].split(','))
        print('different edge order', phase, case, solve)
        left, right = a[1].split(','), b[1].split(',')
        for j, (x, y) in enumerate(zip(left, right)):
            if x != y:
                print('position', j, 'release', x, 'dev', y)
    if op == 'CASE':
        case = d[1]
        stack = []
        position = 0
    elif op == 'IN':
        if d[0] == 'solve':
            assert 'solve' not in stack
            solve = position
        stack.append(d[0])
        position += 1
    elif op == 'OUT':
        stack.pop()

assert phase == 'warm' and not next(expected, None)
save(phase, gates)
