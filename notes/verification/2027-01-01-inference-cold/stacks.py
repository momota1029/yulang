"""Attribute each sampled allocation to the first readable Yuami function."""
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import re
import struct
import subprocess
import sys

addresses = []
names = []
for line in subprocess.check_output(["nm", "-n", "-C", sys.argv[1]], text=True).splitlines():
    match = re.match(r"^([\da-f]+) [tTwW] (.*)", line)
    if match:
        addresses.append(int(match.group(1), 16))
        name = re.sub(r"::h[0-9a-f]{16}$", "", match.group(2))
        names.append(name.replace("yu_core::effect::nominal::syntax::", ""))


def identify(address):
    if addresses[0] <= address <= addresses[-1]:
        return names[bisect_right(addresses, address - 1) - 1]
    return ""


calls = Counter()
cursors = Counter()
volume = Counter()
paths = Counter()
for size, *frames in struct.iter_unpack("25Q", Path(sys.argv[2]).read_bytes()):
    symbols = [identify(a) for a in frames if a]
    path = [v for v in symbols if re.search(r"script::|yu_core::|yu_syntax::|rowan::|surface::", v)]
    name = next(iter(path), "(other)")
    calls[name] += 1
    if name.startswith("<rowan::cursor::NodeData>"):
        cursors[next((v for v in path if "rowan::" not in v), "(other)")] += 1
    volume[name] += size
    paths[tuple(path[:4])] += 1
print("samples", calls.total())
for title, table in [("allocations", calls), ("bytes", volume), ("paths", paths),
                     ("cursor call sites", cursors)]:
    print("\n" + title)
    for name, count in table.most_common(45):
        print(f"{count:9} {100 * count / table.total():5.2f}% {str(name)[:175].rstrip()}")
