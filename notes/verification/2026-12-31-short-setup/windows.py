"""Check point stores, queue pushes and views against independently computed values."""
import csv
from pathlib import Path
import subprocess
import sys

source = r"""my trim xs = case xs:
    [_, ..rest, _] -> rest
    _ -> []
my run n stop =
    my $xs = (0..<n).map \_ -> (0-3)
    &xs[0] = 1
    &xs[n-1] = 7
    my $q = [0]
    for i in 0..<n:
        if i == stop: last
        my j = std::int::mod (i*31) 23
        &xs[j] = $xs[j]+i+1
        &q += [$xs[j]]
    my view = trim $xs
    my saved = $xs
    &xs[1] = 318
    &xs[n-1] = 19
    my a = view.fold 0 \s x -> s+x
    my b = saved.fold 0 \s x -> s+x
    my c = $xs.fold 0 \s x -> s+x
    (a,b,c,view[0],saved[1],$xs[1],$q[stop])
"""


def expected(n, stop):
    xs = [-3] * n
    xs[0], xs[-1] = 1, 7
    q = [0]
    for i in range(stop):
        j = i*31 % 23
        xs[j] += i+1
        q.append(xs[j])
    a, b, first = sum(xs[1:-1]), sum(xs), xs[1]
    xs[1], xs[-1] = 318, 19
    return (a, b, sum(xs), first, first, 318, q[-1])


def check(root, driver):
    folder = root / "windows"
    folder.mkdir()
    paths = []
    results = {}
    for n in (1023, 1024, 1025, 8192):
        for stop in (0, 1, 14, 15, 16, 17, 30, 31, 32, 33, 65):
            path = folder / f"n{n}_{stop}.yu"
            path.write_text(source + f"say: run {n} {stop}\n")
            paths.append(path)
            results[path.stem] = expected(n, stop)
    run = subprocess.run([driver, *paths], text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr)
    print("case\tresult")
    for row in csv.DictReader(run.stdout.splitlines(), delimiter="\t", quoting=csv.QUOTE_NONE):
        name = row["case"]
        answer = results.pop(name)
        if row["result"] != f'"{answer}\\n"':
            raise ValueError((row, answer))
        print(name, answer, sep="\t")
    if results:
        raise ValueError(results)


if __name__ == "__main__":
    check(Path(sys.argv[1]), sys.argv[2])
