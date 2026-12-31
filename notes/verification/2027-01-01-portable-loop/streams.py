"""Growing integer lists. Compute expected values without running Yuami."""
from decimal import Decimal
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(notes / "2026-12-31-recursive-code"))
import measure


def cases():
    n = 2048
    # Keep the original queue and reply sources byte-for-byte.
    yield "queue", """my run n =
    my $queue = [0]
    my $s = 0
    for i in 0..<n:
        my t = $queue[i]+1
        &queue += [t]
        &s += t
    $s
say: run 2048
""", sum(range(1, n+1))

    yield "reply", """act out:
    our give: int -> int
my send n =
    my $q = [0]
    my $s = 0
    for i in 0..<n:
        &q += [$q[i]+1]
        my delta = out::give $q[i+1]
        &s += delta
    $s
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(send 2048, 0)
""", sum(v + (v+1) for v in range(1, n+1))

    # The first difference starts at two and grows by one per iteration.
    yield "neighbors", """my run n =
    my $q = [3,5]
    my $s = 0
    for i in 0..<n:
        &q += [2*$q[i+1]-$q[i]+1]
        &s += $q[i+2]
    $s
say: run 2048
""", sum(3 + 2*j + j*(j-1)//2 for j in range(2, n+2))

    yield "origin", """my run n =
    my $q = [13]
    my $s = 0
    for i in 7..<(n+7):
        &q += [$q[i-7]+i]
        &s += $q[i-6]
    $s
say: run 2048
""", sum(13 + j*(j+13)//2 for j in range(1, n+1))

    # Two interleaved progressions starting at 5 and 7. Vary only how
    # the displacement of the read is supplied to the loop.
    total = sum(5 + 2*(i % 2) + 3*(i//2 + 1) for i in range(n))
    for name, offset, arg in (("captured", "shift", 2), ("computed", "(shift+1)", 1)):
        yield name, f"""my run n shift =
    my $q = [2,3,5,7]
    my $s = 0
    for i in 0..<n:
        &q += [$q[i+{offset}]+3]
        &s += $q[i+4]
    $s
say: run 2048 {arg}
""", total

    yield "saved", """my run n =
    my $q = [3,8]
    my saved = $q
    for i in 0..<n:
        &q += [$q[i+1]+5]
    (builtin::length saved)*100000 + saved[1] + $q[n+1]
say: run 2048
""", 2*100000 + 8 + (8+5*n)

    yield "length", """my run n =
    my $q = [3]
    my $s = 0
    for i in 0..<n:
        &q += [$q[i]+(builtin::length $q)]
        &s += (builtin::length $q) + $q[i+1]
    $s
say: run 2048
""", sum((j+1) + 3 + j*(j+1)//2 for j in range(1, n+1))

    # A reply changes the next append, while the handler adds all requests.
    yield "feedback", """act out:
    our give: int -> int
my send n =
    my $q = [0]
    my $delta = 3
    for i in 0..<n:
        &q += [$q[i]+$delta]
        &delta = out::give i
    $q[n]
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(send 2048, 0)
""", 3 + sum(range(1, n)) + sum(range(n))

    # Neither control reads from the list during the loop.
    for name, guard, start in (("append", "", 0), ("conditional", "if i >= 600: ", 600)):
        values = [3] + [i*(i-4) for i in range(start, n)]
        yield name, f"""my run n =
    my $q = [3]
    for i in 0..<n:
        {guard}&q += [i*i-4*i]
    (builtin::length $q) + $q[1] + $q[1024] + $q[(builtin::length $q)-1]
say: run 2048
""", len(values) + values[1] + values[1024] + values[-1]


def inputs(root, _):
    return root / "streams", [(name, Decimal(answer)) for name, _, answer in cases()]


if __name__ == "__main__":
    mode, root = sys.argv[1], Path(sys.argv[2]).resolve()
    if mode == "prepare":
        folder = root / "streams"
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
