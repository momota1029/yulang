"""Count VM instructions in a throwaway CLI, without collecting timings."""
from collections import Counter
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
data = {}
for group in sys.argv[2:] or ["paths", "cases", "control", "repeated"]:
    for p in sorted((root / group if group == "special" else root / "inputs" / group).glob("*.yu")):
        job = subprocess.run([root / "probe", "run", p], capture_output=True, check=True,
                             text=True, timeout=40)
        if group != "control":
            assert job.stdout == p.with_suffix(".out").read_text()
        sample = Counter()
        for line in job.stderr.splitlines():
            prefix, key, count = line.split()
            assert prefix == "vm-count"
            sample[key] += int(count)
        data[f"{group}/{p.stem}"] = sample
total = sum(data.values(), Counter())
print("operation", "total", *data, sep="\t")
for name, count in total.most_common():
    print(name, count, *(c[name] for c in data.values()), sep="\t")
