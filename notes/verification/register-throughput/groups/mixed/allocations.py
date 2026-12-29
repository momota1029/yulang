"""Count allocator requests for one checked sales run per release CLI path."""
import argparse
import json
import os
from pathlib import Path
from runpy import run_path
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--rows", type=int, default=60_000)
    parser.add_argument("--seed", type=int, default=16002)
    args = parser.parse_args()
    if args.rows <= 0:
        parser.error("expected a positive number of rows")

    here = Path(__file__).resolve().parent
    # measure.py imports a different compare module from tools/script-time.
    benchmark = run_path(str(here / "compare.py"))
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        data, answer = tmp / "input.csv", tmp / "output.txt"
        answer.write_bytes(benchmark["prepare"](data, args.rows, args.seed))
        for name, binary in [("before", args.before), ("after", args.after)]:
            worker = tmp / name
            benchmark["build"](binary.resolve().parent, worker, here / "allocations.rs")
            row = subprocess.check_output(
                [worker, data, answer], env=dict(os.environ, YULANG_CACHE="off"), timeout=220,
            )
            print(json.dumps(dict(name=name, rows=args.rows, seed=args.seed, **json.loads(row))))


if __name__ == "__main__":
    main()
