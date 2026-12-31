"""Check both sides of equal dynamic addresses, including the spill boundary."""
import csv
from pathlib import Path
import subprocess
import sys

source = r"""my run n stop step =
    my $xs = (0..<n).map \_ -> (0-3)
    &xs[0] = 1
    my saved = $xs
    my $s = 0
    for i in 0..<n:
        if i == stop: last
        my j = std::int::mod (i*step) 37
        my k = std::int::mod i 37
        my a = $xs
        my seen = a[k]
        if std::int::mod i 3 == 1:
            &xs[j] = $xs[j]-2
        else:
            &xs[j] = $xs[j]+i+1
        my b = $xs
        &s += b[k] + a[k]*2 + seen*4 + b[j]*8 + a[j]*16
    my after = $xs
    &xs[0] = 23
    ($s,saved[0],after[0],after[9],$xs[0],$xs[36])
"""


def expected(stop, step):
    xs, total = [1] + [-3] * 36, 0
    for i in range(stop):
        j, k = i*step % 37, i % 37
        prev = xs.copy()
        xs[j] += -2 if i % 3 == 1 else i+1
        total += xs[k] + 6*prev[k] + 8*xs[j] + 16*prev[j]
    return total, 1, xs[0], xs[9], 23, xs[36]


def check(root, driver):
    folder = root / "versions"
    folder.mkdir()
    paths, answers = [], {}
    for n in (1023, 1024, 1025, 6889):
        for step in (0, 1, 13):
            for stop in (0, 1, 30, 31, 32, 33, 75):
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
