"""Compare the script and both register entries with independent branch states."""
import csv
from pathlib import Path
import subprocess
import sys

source = r"""act ask:
    our get: int -> int
my choose (f:[ask] _) = catch f:
    ask::get v, k -> choose (k (v+10)) + choose (k (v+20))
    x -> x
say: choose:
    my $xs = (0..<520).map: \i -> i*i
    my $n = 0
    for i in {start}..{end}:
        &xs[0] = $xs[0]+i
        my middle = $xs
        &xs[0] = $xs[0]+2
        if i == {first}: &n += ask::get middle[0]
        if i == {second}: &n += ask::get middle[0]
        if i == {stop}: last
        if i == {skip}: next
        &xs[0] = $xs[0]+$n
    [$xs[0], $n]
"""


def expected(start, end, first, second, stop, skip):
    states = [(0, 0)]
    for i in range(start, end+1):
        updated = []
        for x, n in states:
            middle = x+i
            answers = [n]
            for at in (first, second):
                if i == at:
                    answers = [a+middle+k for a in answers for k in (10, 20)]
            for a in answers:
                updated.append((middle+2+(0 if i in (stop, skip) else a), a))
        states = updated
        if i == stop:
            break
    return [v for pair in states for v in pair]


def check(root, driver):
    folder = root / 'shots'
    folder.mkdir()
    answers = {}
    paths = []
    for start in (-17, 0, 33):
        end = start+35
        for offset in (0, 2, 26, 27, 28, 35):
            first = start+offset
            for gap in (0, 1, 9, 17):
                second = first+gap
                for j, (stop, skip) in enumerate([
                    (end+1, end+1), (first, end+1), (second+1, end+1),
                    (end+1, first), (end+1, second+1)
                ]):
                    path = folder / f's{start}_{offset}_{gap}_{j}.yu'
                    path.write_text(source.format(start=start, end=end, first=first,
                                                  second=second, stop=stop, skip=skip))
                    paths.append(path)
                    answers[path.stem] = expected(start, end, first, second, stop, skip)
    run = subprocess.run([driver, *paths], text=True, capture_output=True, timeout=120)
    if run.returncode:
        raise RuntimeError(run.stderr)
    print('case\tresult')
    for row in csv.DictReader(run.stdout.splitlines(), delimiter='\t', quoting=csv.QUOTE_NONE):
        key = row['case']
        result = answers.pop(key)
        if row['result'] != f'"{result}\\n"':
            raise ValueError((row, result))
        print(key, result, sep='\t')
    if answers:
        raise ValueError(answers)


if __name__ == '__main__':
    check(Path(sys.argv[1]), sys.argv[2])
