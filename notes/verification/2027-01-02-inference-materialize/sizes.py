"""Summarize slot lengths, and the fraction of copied points with no mutable access."""
import collections
import re
import sys

kind = sys.argv[1]
table = collections.defaultdict(collections.Counter)
key = None
for line in sys.stdin:
    if line.startswith("CASE "):
        _, run, case = line.split()
        key = (int(run), int(case))
        assert key not in table
        table[key]
    elif key and line.startswith(kind + " "):
        d = table[key]
        data = list(map(int, re.findall(r"\d+", line)))
        if kind == "COPY":
            size, length, clean, *spans = data
            assert len(spans) == 7
            d["copies"] += 1
            d["logical"] += length
            d["no_write"] += clean * length
            d["clean_arrays"] += clean
            for span, count in zip([1,4,8,16,32,64,128], spans):
                d[f"untouched_{span}"] += count
        else:
            logical, dense, offsets, size, word = data
            d["logical"] += logical
            d["physical"] += dense
            d["offsets"] += offsets
            d["eager_bytes"] += size * logical
            d["payload_bytes"] += size * dense + word * offsets
assert len(table) == 116
fields = list(table[1,0])
print("pass", "case", *fields, sep=",")
for run in (1, 2):
    for name, indexes in [("corpus", range(43)), *[(str(i), [i]) for i in range(43,58)]]:
        d = collections.Counter()
        for i in indexes:
            d.update(table[run,i])
        print(run, name, *(d[f] for f in fields), sep=",")
