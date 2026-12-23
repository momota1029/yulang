#!/usr/bin/env python3
"""Compare compressed values, masking and summaries with S4Vectors."""

import argparse
import json
from pathlib import Path
import subprocess

from compare import HERE, close, literal, run


def verify(args, i, case):
    name = f"runs_{i:02}"
    tags = ["north", "west", "east"]
    labels = [tags[j-1] for j in case["labels"]]
    window = f"{case['start'][0]} {case['width'][0]}"
    src = f"""use std::bioc::vectors::*
my tags = {literal(tags)}
my encode s = if s == tags[0]: 1 else if s == tags[1]: 2 else if s == tags[2]: 3 else: 0
my x = numeric_runs {literal(case['values'])} {literal(case['spans'])}
my s = rle_labels {literal(labels)}
my b = rle_logical {literal(case['keep'])}
my observed = x.keep_runs b
my kept = keep_runs b s
my part = window_runs {window} x
"""
    expected = []
    for key in ("x", "s", "b", "observed", "kept", "window"):
        var = "part" if key == "window" else key
        for field in ("values", "lengths", "ends"):
            value = f"{var}.{field}"
            if field == "values" and key in ("s", "kept"):
                value += ".map encode"
            src += f"say: {value}\n"
            expected.append(case[key][field])
    src += f"""say: x.take_run_values {literal(case['ids'])}
say: (s.window_runs {window}).decode_runs.map encode
say b.sum_runs
say [x.sum_runs,x.mean_runs,x.variance_runs,x.sd_runs,x.median_runs,x.mad_runs]
"""
    expected.extend((case["selected"], case["labelWindow"], case["hits"][0], case["summaries"]))
    close(name, run(args, name, src), expected)
    return sum(len(v) if isinstance(v, list) else 1 for v in expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cli", type=Path)
    parser.add_argument("--rscript", default="Rscript")
    parser.add_argument("--write-yu", type=Path)
    args = parser.parse_args()
    ref = json.loads(subprocess.check_output(
        [args.rscript, "--vanilla", HERE / "reference_runs.R"], timeout=180
    ))
    n = sum(verify(args, i, case) for i, case in enumerate(ref["cases"]))
    print(f"{n} run fields and summaries matched S4Vectors {ref['version'][0]} and R")


if __name__ == "__main__":
    main()
