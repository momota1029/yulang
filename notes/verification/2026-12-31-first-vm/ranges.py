"""Range bodies that require ordinary execution. Derive each answer separately."""
from decimal import Decimal
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / "2026-12-31-recursive-code"))
import measure


def cases():
    yield "digits", """my $s = 0
for i in 1..3000:
    &s = $s + (i.show).len
say $s
""", sum(len(str(i)) for i in range(1, 3001))

    yield "control", """my $s = 0
for 'outer i in 1..3000:
    if i == 2701: last 'outer
    if std::int::mod i 5 == 0: next 'outer
    &s = $s + (i.show).len
say $s
""", sum(len(str(i)) for i in range(1, 2701) if i % 5)

    yield "snapshot", """my $s = ""
my $saved = ""
for i in 0..<1200:
    if i == 400: &saved = $s
    &s = $s + (i.show) + ","
say: ($saved).len*10000 + ($s).len
""", sum(len(str(i))+1 for i in range(400))*10000 + sum(len(str(i))+1 for i in range(1200))

    yield "twice", """act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10) + choose (k 20)
    x -> x
say: choose:
    my $n = 0
    for i in 0..<1024:
        if i == 512: &n = $n + ask::get ()
        &n = $n + (i.show).len
    $n
""", 2 * sum(len(str(i)) for i in range(1024)) + 30

    yield "nested", """my $s = 0
for 'outer i in 1..128:
    for j in 0..<12:
        if j == 10: next 'outer
        &s = $s + ((i+j).show).len
say $s
""", sum(len(str(i+j)) for i in range(1, 129) for j in range(10))


def inputs(root, _):
    folder = root / "ranges"
    return folder, [(name, Decimal(answer)) for name, _, answer in cases()]


if __name__ == "__main__":
    mode, root = sys.argv[1], Path(sys.argv[2]).resolve()
    if mode == "prepare":
        folder = root / "ranges"
        folder.mkdir()
        for name, source, answer in cases():
            (folder / (name + ".yu")).write_text(source)
            (folder / (name + ".out")).write_text(f"{answer}\n")
    elif mode == "measure":
        measure.cases = inputs
        measure.measure(root, mode)
    elif mode == "report":
        measure.report(root)
    else:
        sys.exit(2)
