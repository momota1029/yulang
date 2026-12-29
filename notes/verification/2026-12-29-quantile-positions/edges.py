"""Repeat single quantile checks on both sides of the request-count thresholds."""
from pathlib import Path
import runpy
import sys

D = Path(__file__).resolve().parent
ref = runpy.run_path(str(D.parent / "2026-12-29-quantile-selection/edges.py"))
P, quantile = ref["P"], ref["quantile"]


def generate(folder):
    folder.mkdir(exist_ok=True)
    for n in (127, 2047, 2048, 4095, 4096, 8192, 16383, 16384, 32767, 32768, 32769, 65536, 65537):
        for m in (17, 1048573):
            def item(i):
                k = (i*i*13+19*i) % m
                if 4 <= k <= 12:
                    return 0.0 if i % 2 == 0 else -0.0
                return float(k-8)

            values = [item(i) for i in range(n)]
            ordered = sorted(values)
            src = rf"""use std::stats::*
my xs = (0..<{n}).map: \i ->
    my k = builtin::int_mod (i*i*13+19*i) {m}
    if k > 3 and k < 13:
        if builtin::int_mod i 2 == 0: 0.0 else: -0.0
    else: 1.0*(k-8)
"""
            expected = []
            for count in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16):
                ps = [(P+P)[(7*i+5) % (len(P)+2)] for i in range(count)]
                src += f"say: quantiles {ps} xs\n"
                expected.append([quantile(ordered, p) for p in ps])
            src += "say: iqr xs\nsay: median xs\nsay xs\n"
            expected += [quantile(ordered, 0.75)-quantile(ordered, 0.25),
                         quantile(ordered, 0.5), values]
            path = folder / f"multi-{n}-{m}.yu"
            path.write_text(src)
            path.with_suffix(".out").write_text("".join(f"{x}\n" for x in expected))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
