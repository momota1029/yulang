"""Compare three time_bytecode binaries. Redirect stdout to a TSV file."""

import argparse
import csv
import itertools
import statistics
import subprocess
import sys
from collections import defaultdict
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("pre", "post", "fast"):
        parser.add_argument(name, type=Path)
    binaries = {k: v.resolve() for k, v in vars(parser.parse_args()).items()}
    observations = defaultdict(list)
    reads = {}
    writer = csv.DictWriter(
        sys.stdout,
        fieldnames="run trial case reads median_ns p25_ns p75_ns".split(),
        delimiter="\t",
        lineterminator="\n",
    )
    writer.writeheader()
    for trial, order in enumerate(itertools.permutations(binaries)):
        for run in order:
            text = subprocess.check_output([binaries[run]], text=True)
            seen = set()
            for row in csv.DictReader(text.splitlines(), delimiter="\t"):
                case = row["case"]
                if case in seen or reads.setdefault(case, row["reads"]) != row["reads"]:
                    raise ValueError((case, run, row))
                seen.add(case)
                writer.writerow(dict(run=run, trial=trial, **row))
                observations[case, run].append(int(row["median_ns"]))
            if len(seen) != 4 or seen != reads.keys():
                raise ValueError(f"unexpected case list for {run}: {seen}")
    for case in reads:
        values = [statistics.median(observations[case, k]) for k in binaries]
        change = 100 * (1 - values[-1] / values[0])
        print(case, reads[case], *values, f"{change:.2f}%", file=sys.stderr)


if __name__ == "__main__":
    main()
