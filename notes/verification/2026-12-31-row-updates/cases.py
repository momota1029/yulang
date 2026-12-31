"""Generate update loops and their independent expected results."""
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-tree-folds'))
from trees import emit

dest = Path(sys.argv[1]) / 'cases'
bank = (notes / '2026-12-30-ssa-callbacks/daily/bank.yu').read_text()
emit(dest, 'bank', bank.removeprefix('use std::time::*\n'), 5170300)

for width in range(1, 5):
    fields = ', '.join(f'x{i}: int' for i in range(width))
    init = ', '.join(f'x{i}: i+{i}' for i in range(width))
    step = ', '.join(f'x{i}: x.x{i}+{i+1}' for i in reversed(range(width)))
    total = '+'.join(f'x.x{i}*{i+1}' for i in range(width))
    answer = sum((i+j)*(j+1) for i in range(32) for j in range(width))
    answer += 10000 * sum((j+1)**2 for j in range(width))
    emit(dest, f'width-{width}', rf"""struct row {{{fields}}}
my f n =
    my $rows = (0..<32).map \i -> row {{{init}}}
    for i in 0..<n:
        my j = std::int::mod i 32
        my x = $rows[j]
        &rows[j] = row {{{step}}}
    ($rows).fold 0 \s x -> s+{total}
say: f 10000""", answer)

for name, n in [('short', 64), ('long', 65536), ('overlap', 4096), ('branch', 8192),
                ('three', 6000), ('read', 5000), ('stop', 5000), ('shared', 5000)]:
    rows = [(i, i+1) for i in range(16)]
    total = 0
    for i in range(n):
        j, k = i % 16, (7*i+2) % 16
        a, b = rows[j], rows[k]
        if name == 'stop' and i == 13:
            break
        if name == 'branch' and j >= 7:
            continue
        total += a[1]
        if name == 'read':
            continue
        rows[j] = (a[0]+1, a[1]+2)
        if name == 'three':
            rows[0] = (i, b[1])
        if name == 'overlap':
            rows[j] = (a[0]+3, b[1])
        else:
            rows[k] = (b[0]+5, b[1]+1)
    result = total + sum(x+7*y for x, y in rows)
    work = ['&s = $s+a.y']
    if name != 'read':
        work.append('&rows[j] = item {x: a.x+1, y: a.y+2}')
        if name == 'three':
            work.append('&rows[0] = item {x: i, y: b.y}')
        if name == 'overlap':
            work.append('&rows[j] = item {x: a.x+3, y: b.y}')
        else:
            work.append('&rows[k] = item {x: b.x+5, y: b.y+1}')
    indent = ' ' * (12 if name == 'branch' else 8)
    body = ('\n'+indent).join(work)
    if name == 'branch':
        body = 'if j < 7:\n'+indent+body
    if name == 'stop':
        body = 'if i == 13: last\n'+indent+body
    saved = ''
    if name == 'shared':
        saved = '+(original[9]).y'
        result += 10
    emit(dest, name, rf"""struct item {{x: int, y: int}}
my f n =
    my original = (0..<16).map \i -> item {{x: i, y: i+1}}
    my $rows = original
    my $s = 0
    for i in 0..<n:
        my j = std::int::mod i 16
        my k = std::int::mod (7*i+2) 16
        my a = $rows[j]
        my b = $rows[k]
        {body}
    my total = ($rows).fold 0 \s x -> s+x.x+7*x.y
    total+$s{saved}
say: f {n}""", result)
assert len(list(dest.glob("*.yu"))) == 13
