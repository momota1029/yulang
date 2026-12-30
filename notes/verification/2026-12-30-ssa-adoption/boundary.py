"""Give the first two calls 32767, 32768 or 32769 completed iterations."""
from pathlib import Path
import sys

folder = Path(sys.argv[1])
folder.mkdir()
for work in [32767, 32768, 32769]:
    for cut in [0, 1, 63, 64]:
        # The first call reaches the stop on the last iteration. The
        # second finishes. The third may stop. The fourth finishes.
        calls = [(100000-16384, 16385, 3), (0, work-16384, 4),
                 (100000-cut, 64, 5), (-300, 64, 6)]
        source = """act out:
    our give: int -> int
my numbers(lo:int, n:int) =
    my $a = lo
    for i in lo..<(lo+n):
        my delta = out::give i
        &a += delta
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 100000: total(k (s-v), s+v) else: s-v
    ans -> ans+s
"""
        expected = []
        steps = stops = ahead = native = 0
        for lo, n, seed in calls:
            source += f"say: total(numbers({lo},{n}), {seed})\n"
            a, s = lo, seed
            compiled = ahead >= 32768
            for i in range(lo, lo+n):
                steps += 1
                native += int(compiled)
                if i >= 100000:
                    stops += 1
                    expected.append(s-i)
                    break
                a += s-i
                s += i
                ahead += 1
            else:
                expected.append(a+s)
        prefix = folder/f"work_{work}_{cut}"
        prefix.with_suffix(".yu").write_text(source)
        prefix.with_suffix(".out").write_text("".join(f"{v}\n" for v in expected))
        prefix.with_suffix(".counts").write_text(f"{steps} {stops} {native}\n")
