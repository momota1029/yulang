"""Compare the same two module-wide display requirements in both orders."""

import argparse
import csv
import itertools
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def check(binary, src):
    run = subprocess.run(
        [binary, "check", "--types-full", src], text=True, capture_output=True, timeout=10
    )
    if run.returncode == 0 and run.stdout.startswith("p: "):
        return run.stdout.rstrip()
    match = re.search(r'Ambiguous\("(?:Display|Debug)"\)', run.stderr)
    if run.returncode > 0 and match:
        return match.group()
    raise ValueError((src.read_text(), run.returncode, run.stdout, run.stderr))


def compare(old, new, src):
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow("first second join call old-ab new-ab old-ba new-ba".split())
    values = [("", "1"), ("[2]", "1"), ("[true]", "1"), ("[1]", "2.5"), ('["a"]', "1")]
    for a, b in itertools.product(("debug", "show"), repeat=2):
        for use, other in values:
            left = f"x.{a}"
            right = f"(if true: x[0] else: {other}).{b}"
            rows = []
            for fst, snd in [(left, right), (right, left)]:
                src.write_text(
                    "use std::list::*\nmy id x=x\n"
                    f"my render (x:list _)=({fst},{snd})\nour p=id render\n"
                    + (f"p {use}" if use else "") + "\n",
                    encoding="utf-8",
                )
                rows.append((check(old, src), check(new, src)))
            out.writerow((a, b, other, use, *rows[0], *rows[1]))
            result = rows[0][1]
            if result != rows[1][1] or bool(use) != result.startswith("p: "):
                raise ValueError((src.read_text(), rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        compare(args.before.resolve(), args.after.resolve(), Path(folder) / "order.yu")


if __name__ == "__main__":
    main()
