"""Compare three Yuami entries and an independent prefix-by-prefix model."""
from pathlib import Path
import csv
import subprocess
import sys

source = r"""my run n stop step =
    my $xs = (0..<n).map \_ -> (0-3)
    &xs[0] = 1
    my $ys = $xs
    my saved = $xs
    my $s = 0
    for i in 0..<n:
        if i == stop: last
        my j = std::int::mod (i*step) 37
        my k = std::int::mod i 37
        my a = $xs
        &xs[j] = $xs[j]+i
        my b = $xs
        &ys[k] = $xs[j]-a[k]
        if std::int::mod i 3 == 1:
            &xs[k] = $ys[k]-2
        else:
            &xs[j] = $xs[k]+1
        my c = $xs
        my copy = b
        &xs[k] = $xs[k]+3
        &s += a[j]+2*copy[k]+4*c[j]+8*$xs[j]+16*$ys[k]
    ($s,saved[0],$xs[0],$xs[9],$ys[0],$xs[36])
"""


def expected(stop, step):
    xs, total = [1] + [-3]*36, 0
    ys = xs.copy()
    for i in range(stop):
        j, k = i*step % 37, i % 37
        a = xs.copy()
        xs[j] += i
        b = xs.copy()
        ys[k] = xs[j]-a[k]
        if i % 3 == 1:
            xs[k] = ys[k]-2
        else:
            xs[j] = xs[k]+1
        c = xs.copy()
        xs[k] += 3
        total += a[j]+2*b[k]+4*c[j]+8*xs[j]+16*ys[k]
    return total, 1, xs[0], xs[9], ys[0], xs[36]


def check(root, driver):
    folder = root / "prefixes"
    folder.mkdir()
    paths, answers = [], {}
    for n in (1023, 1024, 1025, 6889):
        for step in (0, 1, 13):
            for stop in (0, 1, 10, 11, 15, 16, 17, 31, 32, 33, 75):
                path = folder / f"n{n}_{step}_{stop}.yu"
                path.write_text(source + f"say: run {n} {stop} {step}\n")
                paths.append(path)
                answers[path.stem] = expected(stop, step)
    run = subprocess.run([driver, *paths], text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr)
    print("case\tresult")
    for row in csv.DictReader(run.stdout.splitlines(), delimiter="\t", quoting=csv.QUOTE_NONE):
        name = row["case"]
        answer = answers.pop(name)
        if row["result"] != f'"{answer}\\n"':
            raise ValueError((row, answer))
        print(name, answer, sep="\t")
    if answers:
        raise ValueError(answers)


if __name__ == "__main__":
    check(Path(sys.argv[1]), sys.argv[2])
