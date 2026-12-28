"""Summarize adjacent stack-pointer differences from frames.gdb on x86-64."""
import re
import sys
from collections import Counter

frames = []
with open(sys.argv[1]) as log:
    for line in log:
        m = re.match(r"^(\d+) (0x[0-9a-f]+) (.*)", line)
        if m:
            assert int(m[1]) == len(frames)
            frames.append((int(m[2], 16), m[3]))
assert len(frames) > 1
size, count = Counter(), Counter()
for (a, name), (b, _) in zip(frames, frames[1:]):
    size[name] += b - a
    count[name] += 1
print("frames", len(frames), "bytes", sum(size.values()))
print("bytes count mean function")
for name, n in size.most_common(28):
    print(n, count[name], n // count[name], name.split("Driver>::")[-1])
