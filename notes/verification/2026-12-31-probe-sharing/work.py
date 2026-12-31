"""Read the output of the count_sources tests. Do not use their elapsed times."""
from collections import defaultdict
from pathlib import Path
import re
import sys

names = "stationarity regression overlap arithmetic wide-array wide-tuple wide-mixed distinct-array distinct-tuple".split()
stages = "body omit probe snapshot open attempt leaf resumed align values".split()


bins = ['0-32', '33-127', '128+']


def read(path):
    src = Path(path).read_text()
    assert "test result: ok. 1 passed" in src, path
    case = None
    out = defaultdict(lambda: [0, 0, 0])
    numbers = []
    for line in src.splitlines():
        if mark := re.search(r"\bCASE (\d+)$", line):
            number = int(mark.group(1))
            numbers.append(number)
            case = names[number]
        if line.startswith("COUNT "):
            _, tag, ports, pending, *_ = line.split()
            assert case and tag in stages
            data = [1, int(ports), int(pending)]
        elif line.startswith("EXTEND "):
            tag = "extension"
            data = [1, *map(int, line.split()[1:])]
        else:
            continue
        keys = [(case, tag)]
        if tag != "extension":
            n = data[1]
            size = bins[0] if n <= 32 else bins[1] if n < 128 else bins[2]
            keys.append((case, tag, size))
        for key in keys:
            row = out[key]
            for i, value in enumerate(data):
                row[i] += value
    assert numbers == list(range(len(names)))
    return out


old, new = map(read, sys.argv[1:3])
with Path(sys.argv[3]).open("w") as f:
    print("case", "stage", "size", "calls_before", "ports_before", "pending_before",
          "calls_after", "ports_after", "pending_after", sep="\t", file=f)
    for name in names[:2]:
        for stage in ["body", "probe", "snapshot", "align"]:
            for size in bins:
                key = (name, stage, size)
                print(*key, *old[key], *new[key], sep="\t", file=f)

print("case", "stage", "calls_before", "ports_before", "pending_before",
      "calls_after", "ports_after", "pending_after", sep="\t")
for name in names:
    for stage in stages:
        print(name, stage, *old[name, stage], *new[name, stage], sep="\t")
    print(name, *new[name, "extension"], sep="\t", file=sys.stderr)
