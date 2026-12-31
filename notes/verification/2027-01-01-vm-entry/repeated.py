"""Repeated range construction. Derive the integer results outside the VM."""
from decimal import Decimal
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / '2026-12-31-recursive-code'))
import measure


def cases():
    n = 2048
    rows = range(1, n+1)
    prefix = f"my $s = 0\nfor j in 1..{n}:\n"
    suffix = "\nsay $s\n"
    total = sum(sum(range(j, j+3)) for j in rows)
    yield "walk", prefix + """    for i in j..<(j+3):
        &s += i""" + suffix, total
    yield "fold", prefix + r"""    &s += (j..(j+2)).fold 0: \t i -> t+i""" + suffix, total
    yield "map", prefix + r"""    my xs = (j..<(j+3)).map: \i -> i+2
    &s += xs[1]""" + suffix, sum(j+3 for j in rows)
    yield "exit", prefix + """    for i in j<..:
        &s += i
        if i == j+3: last""" + suffix, total+3*n
    yield "text", prefix + """    my i = std::int::mod j 5
    &s += (std::text::str::index_range "abcdefgh" (i..<(i+3))).len""" + suffix, 3*n
    yield "wide", prefix + """    my k = 9223372036854775807+j
    for i in k..(k+1):
        &s += i-k""" + suffix, n


def inputs(root, _):
    return root / "repeated", [(name, Decimal(answer)) for name, _, answer in cases()]


if __name__ == "__main__":
    mode, root = sys.argv[1], Path(sys.argv[2]).resolve()
    if mode == "prepare":
        folder = root / "repeated"
        folder.mkdir()
        for name, source, answer in cases():
            (folder / (name + ".yu")).write_text(source)
            (folder / (name + ".out")).write_text(f"{answer}\n")
        (root / "plain" / "repeated").symlink_to(folder)
    elif mode == "measure":
        measure.cases = inputs
        measure.measure(root, mode)
    elif mode == "report":
        measure.report(root)
    else:
        sys.exit(2)
