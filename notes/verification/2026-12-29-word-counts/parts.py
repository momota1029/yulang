"""Split the supplied word count at the two data dependencies."""
from pathlib import Path
import statistics
import sys

SIZES = (375, 750, 1500, 3000, 6000)
STEPS = r"""
my run n =
    my a = clock::now()
    my xs = keys(n, 42, [])
    my b = clock::now()
    my m = xs.fold (std::data::map::empty less) bump
    my c = clock::now()
    my h = m.fold 0 \h (_, v) -> std::int::mod (h*31 + v) 1000003
    my d = clock::now()
    say h
    say: b.epoch_nanos - a.epoch_nanos
    say: c.epoch_nanos - b.epoch_nanos
    say: d.epoch_nanos - c.epoch_nanos
"""


def answer(n):
    s, counts = 42, {}
    for _ in range(n):
        s = (s*1103515245+12345) % 2147483648
        word = "w" + str(s//65536 % 1000)
        counts[word] = counts.get(word, 0)+1
    h = 0
    for key in sorted(counts):
        h = (h*31+counts[key]) % 1000003
    return h


def generate(original, target):
    source = (original / "yu" / "words.yu").read_text()
    setup, body = source.split("my words n =")
    assert "keys(n, 42, [])" in body and "words 3000" in body
    target.mkdir(exist_ok=True)
    (target / "parts.yu").write_text(setup+STEPS+"".join(
        f"for _ in 1..15: run {n}\n" for n in SIZES))
    for n in SIZES:
        path = target / f"pure-{n}.yu"
        path.write_text(source.split("my a0 =")[0].replace("use std::time::*\n", "") + f"say: words {n}\n")
        path.with_suffix(".out").write_text(f"{answer(n)}\n")


def report(path):
    raw = list(map(int, path.read_text().split()))
    assert len(raw) == len(SIZES)*15*4
    for i, n in enumerate(SIZES):
        group = raw[i*60:(i+1)*60]
        assert group[::4] == [answer(n)]*15
        def fmt(data):
            xs = [x / 1e6 for x in data[5:]]
            return f"{statistics.median(xs):.3f} ({min(xs):.3f}–{max(xs):.3f})"
        print(n, *(fmt(group[j::4]) for j in range(1, 4)))


if __name__ == "__main__":
    if len(sys.argv) == 3:
        generate(Path(sys.argv[1]), Path(sys.argv[2]))
    else:
        report(Path(sys.argv[1]))
