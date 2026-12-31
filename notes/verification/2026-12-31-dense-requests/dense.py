"""Cross the payload, handler state and point at which the middle word is read."""
from itertools import product
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-loop-handoff'))
from cases_order import cold, measure, inputs

N = 2048


def programs():
    for number, state, saved in product((False, True), repeat=3):
        name = ('int' if number else 'unit') + ('State' if state else 'Only') + ('Saved' if saved else 'Word')
        typ, var, arg = ('int', 'v', 'i') if number else ('()', '()', '()')
        reply = '(v+10)' if number else '10'
        handler = f"""my choose (f:[ask] _) = catch f:
    ask::get {var}, k -> choose (k {reply})
    x -> x
say: choose:
"""
        if state:
            handler = f"""my choose(f:[ask] _, s:int) = catch f:
    ask::get {var}, k -> choose(k {reply}, s+1)
    x -> x+s
say: choose(run {N}, 0)
"""
        body = f"""    my $xs = (0..<1024).map \\_ -> (1-1)
    my $n = 0
    for i in 0..<n:
        &xs[0] = $xs[0]+1
        my middle = {'$xs' if saved else '$xs[0]'}
        &xs[0] = $xs[0]+2
        &n += ask::get {arg} + {'middle[0]' if saved else 'middle'}
    $xs[0]+$n
"""
        src = f'act ask:\n    our get: {typ} -> int\n'
        src += 'my run n =\n'+body+handler if state else handler+body.replace('0..<n:', f'0..<{N}:')
        answer = 3*N + sum(3*i+1 + 10 + (i if number else 0) for i in range(N))
        yield name, src, answer + (N if state else 0)
    yield 'fold', r"""act ask:
    our get: () -> int
my run n = (0..<n).fold 0 \s i -> s + ask::get () + i
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10)
    x -> x
say: choose (run 2048)
""", sum(i+10 for i in range(N))
    yield 'double', r"""act ask:
    our get: () -> int
my count(f:[ask] _, s:int) = catch f:
    ask::get (), k -> count(k s, s+1)
    x -> x+s
my run n =
    my $total = 0
    for i in 0..<n:
        &total += ask::get ()
        &total += ask::get ()
    $total
say: count(run 2048, 0)
""", sum(range(2*N+1))


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('enable assertions')
    mode, root = sys.argv[1], Path(sys.argv[2]).resolve()
    cold.cases = [name for name, _, _ in programs()]
    measure.cases = inputs
    if mode == 'prepare':
        folder = root / 'cases'
        folder.mkdir(parents=True)
        for name, src, answer in programs():
            (folder / (name+'.yu')).write_text(src)
            (folder / (name+'.out')).write_text(str(answer)+'\n')
    elif mode == 'cold':
        cold.measure(root) if root.is_dir() else cold.report(root)
    elif mode == 'warm':
        measure.measure(root, 'warm') if root.is_dir() else measure.report(root)
    else:
        raise ValueError(mode)
