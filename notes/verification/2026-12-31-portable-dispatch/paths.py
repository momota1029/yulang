"""Use computed answers and the same running protocol as the loop memory checks."""
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-loop-handoff'))
from cases_order import cold, inputs, measure


def programs(root):
    for name in ('offset', 'resume', 'changing'):
        folder = root / ('reentry/cases' if name == 'changing' else 'cases')
        yield name, (folder / (name + '.yu')).read_text(), int((folder / (name + '.out')).read_text())
    inner = (notes / '2026-12-31-inner-loops/cases/give.yu').read_text()
    total, state = 0, 2
    for i in range(131):
        total += i
        for k in range(i % 5, 0, -1):
            total += state + k
            state += 1
    yield 'inner', inner.replace('run 4096', 'run 131'), total + state

    yield 'queue100', """act out:
    our give: int -> int
my numbers n =
    my $q = [0]
    my $s = 0
    for i in 0..<n:
        if i == 100: last
        &q += [$q[i]+1]
        my delta = out::give $q[i+1]
        &s += delta
    $s
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(numbers 256, 0)
""", sum(2*i+1 for i in range(1, 101))

    yield 'stop', """act out:
    our give: int -> ()
my numbers n =
    my $q = [0]
    for i in 0..<n:
        &q += [$q[i]+1]
        out::give $q[i+1]
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 10: total(k (), s+v) else: s
    _ -> s
say: total(numbers 256, 0)
""", sum(range(10))

    for name, guard, keep in (
        ('inside', 'x > 1 and x < 8 and y > 0 and y < 6', lambda x, y: 1 < x < 8 and 0 < y < 6),
        ('border', 'x == 0 or y == 0 or x == 8 or y == 6', lambda x, y: x in (0, 8) or y in (0, 6)),
        ('mixed', '(x < 4 and y > 3) or (x > 5 and y < 3)', lambda x, y: x < 4 and y > 3 or x > 5 and y < 3),
        ('either', 'x < 4 or y > 5', lambda x, y: x < 4 or y > 5),
    ):
        yield name, f"""act out:
    our give: int -> int
my sum n =
    my $s = 0
    for i in 0..<n:
        my x = std::int::mod i 9
        my y = std::int::div i 9
        if {guard}:
            &s += out::give i
        else:
            &s += x
    $s
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(sum 72, 0)
""", sum(2*i+1 if keep(i % 9, i//9) else i % 9 for i in range(72))

    src = (root / 'cases/variable.yu').read_text()
    yield 'variable91', src.replace('run 2048', 'run 91').replace('n-2047', 'n-90'), sum(
        x*i + y for i in range(91) for x,y in [(1,2),(3,4),(5,6)] if i > y)

    yield 'pair', r"""my xs = (0..<131).map: \i -> (i,i+1)
say: xs.fold 0 \s (x,y) -> if x < 42: s+x else: s-y
""", sum(i if i < 42 else -i-1 for i in range(131))


if __name__ == '__main__':
    mode, p = sys.argv[1], Path(sys.argv[2]).resolve()
    if not __debug__:
        raise ValueError('enable assertions')
    if mode == 'prepare':
        folder = p / 'cases'
        folder.mkdir(parents=True)
        for name, src, answer in programs(p.parent):
            (folder / (name+'.yu')).write_text(src)
            (folder / (name+'.out')).write_text(str(answer)+'\n')
    elif mode in ('cold', 'warm'):
        runner = cold if mode == 'cold' else measure
        cold.cases = "border changing either inner inside mixed offset pair queue100 resume stop variable91".split()
        if p.is_dir():
            assert cold.cases == sorted(q.stem for q in (p / 'cases').glob('*.yu'))
            assert len(cold.cases) == 12
            measure.cases = inputs
            cold.measure(p) if mode == 'cold' else measure.measure(p, mode)
        else:
            runner.report(p)
