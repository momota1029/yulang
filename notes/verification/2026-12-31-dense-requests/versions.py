"""Check saved reads before, across and after a conditional write."""
import csv
from itertools import product
from pathlib import Path
import subprocess
import sys


def programs():
    for mode, shift, period, initial in product(
            ('early', 'joined', 'late'), (0, 1), (1, 4, 13), (0, 9223372036854775600)):
        name = f'{mode}_{shift}_{period}_{int(initial != 0)}'
        before = 'my saved = $xs'
        branch = 'if builtin::int_mod i 3 == 1: &xs[j] = i+20'
        overwrite = '&xs[j] = i+40'
        parts = {
            'early': (before, branch, overwrite),
            'joined': (branch, before, overwrite),
            'late': (branch, overwrite, before)
        }
        block = '\n        '.join(parts[mode])
        source = f"""act ask:
    our get: () -> int
my choose (x:[ask] _) = catch x:
    ask::get (), k -> choose (k 11)
    y -> y
say: choose:
    my $xs = [1,2,3,4,5,6,7]
    my $ys = $xs
    my $n = {initial}
    for i in 0..<131:
        my j = builtin::int_mod i 7
        my r = {'j' if shift == 0 else 'builtin::int_mod (i+1) 7'}
        &xs[j] = i+10
        &ys[j] = i+60
        {block}
        &xs[j] = $xs[j]+3
        if builtin::int_mod i {period} == 0: &n += ask::get () + saved[r]
        &n += $ys[j]
    ($n, $xs[0], $ys[0])
"""
        xs, ys = list(range(1, 8)), list(range(1, 8))
        n = initial
        for i in range(131):
            j = i % 7
            r = (i+shift) % 7
            xs[j], ys[j] = i+10, i+60
            old = xs[r]
            if i % 3 == 1:
                xs[j] = i+20
            joined = xs[r]
            xs[j] = i+40
            saved = {'early': old, 'joined': joined, 'late': xs[r]}[mode]
            xs[j] += 3
            if i % period == 0:
                n += 11+saved
            n += ys[j]
        yield name, source, (n, xs[0], ys[0])


def check(root, driver):
    folder = root / 'reads'
    folder.mkdir()
    answers, paths = {}, []
    for name, source, answer in programs():
        path = folder / (name+'.yu')
        path.write_text(source)
        answers[name] = answer
        paths.append(path)
    run = subprocess.run([driver, *paths], text=True, capture_output=True, timeout=90)
    if run.returncode:
        raise RuntimeError(run.stderr)
    print('case\tresult')
    for row in csv.DictReader(run.stdout.splitlines(), delimiter='\t', quoting=csv.QUOTE_NONE):
        name = row['case']
        answer = answers.pop(name)
        if row['result'] != f'"{answer}\\n"':
            raise ValueError((row, answer))
        print(name, answer, sep='\t')
    if answers:
        raise ValueError(answers)


if __name__ == '__main__':
    check(Path(sys.argv[1]), sys.argv[2])
