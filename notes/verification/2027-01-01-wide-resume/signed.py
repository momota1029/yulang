"""Per-evaluation times in microseconds, excluding the three warm-up trials."""
import csv
import sys
from pathlib import Path
from statistics import median

print("cpu n doubles moves signed_doubles signed_moves binary_us signed_us three_us speed low high".replace(" ", "\t"))
for cpu in sys.argv[2:]:
    with (Path(sys.argv[1]) / f"signed-{cpu}.tsv").open() as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t") if int(r["trial"]) >= 0]
    for n in sorted({int(r["n"]) for r in rows}):
        cases = [r for r in rows if int(r["n"]) == n]
        assert len(cases) == 9
        first = cases[0]
        count = [first[k] for k in ("bits", "moves", "signed_bits", "signed_moves")]
        a, b, c = ([int(r[k+"_ns"])/int(r["reps"])/1000 for r in cases]
                   for k in ("binary", "signed", "three"))
        speed = [x/y for x, y in zip(a,b)]
        values = median(a), median(b), median(c), median(a)/median(b), min(speed), max(speed)
        print(cpu, n, *count, *(f"{v:.3f}" for v in values), sep="\t")
