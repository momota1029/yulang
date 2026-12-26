"""Linux single-CPU comparison of public mixed-column sales grouping."""
import argparse
import csv
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from measure import build


def prepare(path, rows, seed):
    rng = random.Random(seed)
    with path.open("w", encoding="ascii", newline="") as stream:
        stream.write("shop,price,units\n")
        for _ in range(rows):
            key = rng.randrange(1000)
            price = rng.randrange(-2000, 2001) / 4
            units = rng.randrange(241) / 8
            stream.write(f"shop-{key:04},{price},{units}\n")
    # Check with exact fixed-point integers in 1/8 and 1/32 units.
    shops = {}
    with path.open("r", encoding="ascii", newline="") as stream:
        for row in csv.DictReader(stream):
            key = row["shop"]
            p = int(Decimal(row["price"]) * 4)
            q = int(Decimal(row["units"]) * 8)
            n, qty, total = shops.get(key, (0, 0, 0))
            shops[key] = n + 1, qty + q, total + p*q
    return "".join(f"({key}, {n}, {q/8}, {t/32})\n"
                   for key, (n, q, t) in shops.items()).encode("ascii")


def compare(args, tmp):
    path = tmp / "input.csv"
    answer = tmp / "output.txt"
    expected = prepare(path, args.rows, args.seed)
    answer.write_bytes(expected)
    info = dict(cpu=args.cpu, rows=args.rows, seed=args.seed, groups=expected.count(b"\n"),
                csv_bytes=path.stat().st_size, csv_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                output_sha256=hashlib.sha256(expected).hexdigest())
    for name in ("before", "after"):
        build(getattr(args, name).resolve().parent, tmp / name, HERE / "resident.rs")
    commands = {
        "before": [tmp / "before", "before"],
        "after": [tmp / "after", "after"],
        "rust": [tmp / "before", "rust"],
        "polars": [sys.executable, "-B", HERE / "polars.py"],
        "data.table": ["Rscript", "--vanilla", HERE / "groups.R"],
    }
    os.sched_setaffinity(0, {args.cpu})
    os.environ.update(
        YULANG_CACHE="off", POLARS_MAX_THREADS="1", POLARS_ASYNC_THREAD_COUNT="1",
        R_DATATABLE_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
        MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1", RAYON_NUM_THREADS="1",
    )
    for pos, (name, command) in enumerate(commands.items()):
        proc = [*command, path, answer] + (["--check"] if args.check else [])
        output = subprocess.check_output(proc, timeout=220, text=True)
        rows = [json.loads(s) for s in output.splitlines()]
        if len(rows) != (1 if args.check else 4):
            raise ValueError(output)
        for sample, row in enumerate(rows):
            if (row["name"], row["sample"]) != (name, sample):
                raise ValueError(row)
            if args.check and row.get("checked") is not True:
                raise ValueError(row)
            print(json.dumps(dict(position=pos, **info, **row)), flush=True)
        if not args.check:
            for key in ("wall_ns", "cpu_ns"):
                xs = [r[key] / 1e6 for r in rows[1:]]
                print(f"{name} {key} {median(xs):.3f} ({min(xs):.3f}–{max(xs):.3f}) ms",
                      file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--cpu", type=int, default=8)
    parser.add_argument("--rows", type=int, default=60_000)
    parser.add_argument("--seed", type=int, default=16002)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.cpu not in os.sched_getaffinity(0) or args.rows <= 0:
        parser.error("expected an available CPU and a positive number of rows")
    with TemporaryDirectory() as directory:
        compare(args, Path(directory))


if __name__ == "__main__":
    main()
