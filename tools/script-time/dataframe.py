"""Compare four model samples from one CSV on a single release build."""

import argparse
import json
import tempfile
from pathlib import Path

from compare import collect, compile_worker, summarize

ROWS = 2048
COMMON = r"""
use std::stats::*
my name = case args::get():
    [p] -> p
    _ -> builtin::abort "expected one CSV path"
my path = std::text::path::of_bytes: std::text::str::to_bytes name
my text = std::io::file::read_text path
"""
RAW = r"""
use std::stats::table::*
use std::stats::model_data::*
my data = delimited "," text
my prepare j = model_frame j [0,1] [] data
"""
TYPED = r"""
use std::stats::dataframe::*
use std::stats::frame_model::*
my schema = [float_type,float_type,float_type,float_type,float_type,float_type]
my data = delimited_frame "," schema text
my prepare j = frame_sample j [0,1] [] data
"""
CONSUME = r"""
for j in 2..<6:
    my s = prepare j
    say: builtin::length s.indices
    say: sum s.y
    say: sum: s.rows.map: \row -> row[0]+2.0*row[1]
"""


def fixtures(directory):
    data = directory / "samples.csv"
    checks = directory / "expected.txt"
    rows = [
        [None if (i + 7 * j) % 31 == 0 else (i * (j + 3)) % 127 - 61 for j in range(6)]
        for i in range(ROWS)
    ]
    with data.open("w", encoding="utf-8") as stream:
        print("x,z,y1,y2,y3,y4", file=stream)
        for row in rows:
            print(",".join("NA" if x is None else str(x) for x in row), file=stream)
    with checks.open("w", encoding="utf-8") as stream:
        for j in range(2, 6):
            kept = [r for r in rows if None not in (r[0], r[1], r[j])]
            print(len(kept), file=stream)
            print(float(sum(r[j] for r in kept)), file=stream)
            print(float(sum(r[0] + 2 * r[1] for r in kept)), file=stream)
    args = {}
    for build, body in [("baseline", RAW), ("candidate", TYPED)]:
        script = directory / f"{build}.yu"
        script.write_text(COMMON + body + CONSUME, encoding="utf-8")
        args[build] = [script, data, checks, "1"]
    return args


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path, help="release directory with libyu_core.rlib")
    parser.add_argument("--cpu", type=int, required=True)
    options = parser.parse_args()
    cases = [f"four samples, {ROWS} rows"]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        args = fixtures(directory)
        worker = directory / "worker"
        compile_worker(options.release, worker, "fields.rs")
        binaries = {name: worker for name in args}
        records = collect(binaries, options.cpu, cases, 1, args, peak_rss=True)
    for record in records:
        print(json.dumps(record))
    summarize(records, cases)


if __name__ == "__main__":
    main()
