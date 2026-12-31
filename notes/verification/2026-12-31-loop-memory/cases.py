"""Use the existing BFS variants and the common two-version timing protocol."""
from decimal import Decimal
from pathlib import Path
import sys

notes = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(notes / name) for name in (
    '2026-12-31-first-traversal', '2026-12-30-small-iterators',
    '2026-12-31-recursive-code')]
import cold
import measure
from variants import generate


def prepare(root):
    daily = notes / "2026-12-31-call-windows" / "daily"
    folder = root / "cases"
    # The strict compiler does not import the unused timing module.
    src = (daily / "bfs.yu").read_text().removeprefix("use std::time::*\n")
    prefix, marker, _ = src.partition("say: f()")
    assert marker
    (root / "prefix.yu").write_text(prefix)
    generate(folder, root / "prefix.yu")
    assert (folder / "bfs.yu").read_text().strip() == src.strip()
    (folder / "knapsack.yu").write_text(
        (daily / "knapsack.yu").read_text().removeprefix("use std::time::*\n"))
    best = [0]*1001
    for i in range(1, 41):
        w, v = 3 + i*17 % 29, 5 + i*31 % 47
        for c in range(1000, w-1, -1):
            best[c] = max(best[c], best[c-w] + v)
    (folder / "knapsack.out").write_text(f"{best[1000]}\n")
    (folder / "reply.yu").write_text("""act out:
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
""")
    (folder / "reply.out").write_text(f"{2048*2050}\n")


def inputs(root, _):
    folder = root / "cases"
    return folder, [(k, Decimal((folder/(k+".out")).read_text())) for k in cold.cases]


if __name__ == "__main__":
    mode, path = sys.argv[1], Path(sys.argv[2]).resolve()
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    cold.cases = "bfs bound inline negative offset open pairs queue variable reply knapsack".split()
    measure.cases = inputs
    if mode == "prepare":
        prepare(path)
    elif mode == 'cold':
        cold.measure(path) if path.is_dir() else cold.report(path)
    elif mode == 'warm':
        measure.measure(path, mode) if path.is_dir() else measure.report(path)
    else:
        raise ValueError(mode)
