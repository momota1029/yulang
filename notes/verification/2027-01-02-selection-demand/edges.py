"""Classify dynamic scalar batches by their next forward edge."""
from collections import Counter
import sys

counts = Counter()
runs = Counter()


def show():
    for name in sorted(counts):
        print(name, counts[name], runs[name])
    counts.clear()
    runs.clear()


for line in sys.stdin:
    if not line.startswith("edge "):
        show()
        print(line.strip())
        continue
    _, pc, base, n, unique, label, gap, pending, contiguous, arm = line.split()
    n, unique = int(n), int(unique)
    def add(name):
        counts[name] += n
        runs[name] += 1
    add("all")
    add("next_" + label)
    if label == "feeds":
        add("direct" if gap == "0" else "later")
        if unique == n:
            add("single")
            add("single_" + ("direct" if gap == "0" else "later"))
            add("pending_" + pending)
            add("input_contiguous_" + contiguous)
show()
