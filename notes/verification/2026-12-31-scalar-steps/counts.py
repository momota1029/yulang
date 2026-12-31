"""Read inclusive instruction counts, keeping the two scopes separate."""
from pathlib import Path
import sys

print("case\tversion\tsecond_run\tportable_both_runs")
for case in ["branch", "divide", "scan", "repeat", "captured", "negative"]:
    for name in ["base", "jit"]:
        lines = (Path(sys.argv[1]) / f"{case}-{name}.txt").read_text().splitlines()

        def instructions(label):
            [item] = [s for s in lines if " * " in s and label in s]
            return int(item.split()[0].replace(",", ""))

        print(case, name, instructions(":count::measured::"),
              instructions("::ssa::portable::run "), sep="\t")
