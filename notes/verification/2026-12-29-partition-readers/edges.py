"""Exercise the boundary at each shared partition and both sides of each size cutoff."""
from bisect import bisect_left, bisect_right
from pathlib import Path
import runpy
import sys

D = Path(__file__).resolve().parent
ref = runpy.run_path(str(D.parent / "2026-12-29-quantile-selection/edges.py"))
quantile = ref["quantile"]


def crossings(xs, base, levels):
    if len(xs) < 512 or not levels:
        return []
    step = len(xs)//4
    pivot = sorted(xs[step*i] for i in (1, 2, 3))[1]
    left, right = [x for x in xs if x < pivot], [x for x in xs if x > pivot]
    lo, hi = base+len(left), base+len(xs)-len(right)
    return ([lo, hi] + crossings(left, base, levels-1)
            + crossings(right, hi, levels-1))


def generate(folder, expanded=False):
    folder.mkdir(exist_ok=True)
    thresholds = ((4096, 24), (32768, 32), (65536, 48), (131072, 64)) if expanded else (
        (16384, 6), (32768, 8), (65536, 12), (131072, 16))
    for threshold, count in thresholds:
        for n in (threshold-1, threshold, threshold+1):
            for mod in (17, 1048573):
                def item(i):
                    k = (i*i*13+19*i) % mod
                    if 4 <= k <= 12:
                        return 0.0 if i%2 == 0 else -0.0
                    return float(k-8)

                xs = [item(i) for i in range(n)]
                sample = [xs[i*(n//17)] for i in range(17)]
                ordered = sorted(xs)
                # Complete the requests in a different order from the ranks.
                edges = crossings(xs, 0, 3 if expanded else 2)
                edges += [bisect_left(ordered, 0.0), bisect_right(ordered, 0.0)]
                ps = [(k-0.5)/(n-1) for k in reversed(edges) if 0 < k < n]
                ps.extend([0.5, 1.0, 0.0, 0.25, 0.75, 0.5] + ref["P"])
                if expanded:
                    ps.extend(((i*37+11) % 128)/128 for i in range(72))
                # A sample with few turns uses the stable-order fallback.
                ups = sum(a < b for a, b in zip(sample, sample[1:]))
                downs = sum(a > b for a, b in zip(sample, sample[1:]))
                print(n, mod, min(ups, downs) > 1, len(edges))
                source = rf"""use std::stats::*
my xs = (0..<{n}).map: \i ->
    my k = builtin::int_mod (i*i*13+19*i) {mod}
    if k > 3 and k < 13:
        if builtin::int_mod i 2 == 0: 0.0 else: -0.0
    else: 1.0*(k-8)
"""
                answers = []
                prefix = (19, 20) if expanded else (0, 1, 3, 4)
                for m in (*prefix, count-1, count, count+1):
                    for qs in (ps[:m], ps[-m:] if m else [], [0.5]*m):
                        source += f"say: quantiles {qs} xs\n"
                        answers.append([quantile(ordered, p) for p in qs])
                path = folder / f"cross-{n}-{mod}.yu"
                path.write_text(source)
                path.with_suffix(".out").write_text("".join(f"{x}\n" for x in answers))


if __name__ == "__main__":
    generate(Path(sys.argv[1]), expanded="--expanded" in sys.argv[2:])
