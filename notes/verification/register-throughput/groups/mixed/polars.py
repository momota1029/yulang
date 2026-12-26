"""Resident Polars comparison for table.yu."""

import json
from pathlib import Path
import sys
from time import perf_counter_ns, process_time_ns

# Keep this worker's filename from shadowing the installed package.
here = Path(__file__).resolve().parent
sys.path[:] = [p for p in sys.path if Path(p).resolve() != here]
import polars as pl


def grouped(path):
    rows = pl.read_csv(
        path, has_header=True, quote_char=None,
        schema={"shop": pl.String, "price": pl.Float64, "units": pl.Float64},
    )
    groups = rows.group_by("shop", maintain_order=True).agg(
        pl.len(),
        pl.col("units").sum(),
        (pl.col("price") * pl.col("units")).sum().alias("revenue"),
    )
    # The fixture's bounded multiples of 1/32 print exactly as decimals.
    # Match the positive zero used to initialize the two sums in table.yu.
    return "".join(
        f"({shop}, {n}, {qty + 0.0}, {revenue + 0.0})\n"
        for shop, n, qty, revenue in groups.iter_rows()
    ).encode("ascii")


def main():
    args = sys.argv[1:]
    paired = len(args) > 2 and args[-1] == "--paired"
    if paired:
        args.pop()
    if len(args) < 2 or args[2:] not in ([], ["--check"]):
        raise SystemExit("expected INPUT.csv OUTPUT.txt [--check] [--paired]")
    check = len(args) == 3
    expected = Path(args[1]).read_bytes()
    count = int(sys.stdin.readline()) if paired else (1 if check else 4)
    for sample in range(count):
        if paired and sys.stdin.readline() != f"{sample}\n":
            raise ValueError(f"expected sample {sample}")
        if not check:
            wall, cpu = perf_counter_ns(), process_time_ns()
        actual = grouped(args[0])
        if not check:
            cpu, wall = process_time_ns() - cpu, perf_counter_ns() - wall
        if actual != expected:
            raise ValueError(f"polars output mismatch in sample {sample}")
        result = dict(checked=True) if check else dict(wall_ns=wall, cpu_ns=cpu)
        print(json.dumps(dict(name="polars", sample=sample, **result)), flush=True)


if __name__ == "__main__":
    main()
