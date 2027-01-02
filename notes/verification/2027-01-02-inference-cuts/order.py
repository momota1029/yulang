"""Only sort named maps in the verbose audit. Retain the order of every list."""
import csv
import re
from collections import Counter
from pathlib import Path
import sys

from timing import write
from extract import targets

pairs = {"(": ")", "[": "]", "{": "}"}
names = ("calls", "entries", "bodies")
tokens = re.compile(r'"(?:[^"\\]|\\.)*"|[()\[\]{}]|, |[^"()\[\]{},]+|,')


def ordered(text):
    def group(end, sort):
        parts = [""]
        for token in it:
            if token in pairs:
                field = parts[-1].split(": ", 1)[0].strip()
                parts[-1] += token + group(pairs[token], token == "{" and field in names) + pairs[token]
            elif token in pairs.values():
                assert end == token
                if sort:
                    parts.sort()
                return ", ".join(parts)
            elif token == ", ":
                parts.append("")
            else:
                parts[-1] += token
        assert end is None
        return ", ".join(parts)
    source = tokens.findall(text)
    assert "".join(source) == text
    it = iter(source)
    return group(None, False)


def summarize(folder):
    earlier = targets()
    records = []
    with (folder/"detail.events").open() as f:
        for line in f:
            op, *args = line.split(maxsplit=4)
            if op == "case":
                i = int(args[1])
            elif op == "job":
                module, start, end = args[:3]
                key = (module, int(start), int(end))
                counts = Counter()
                diffs = []
            elif op == "detail":
                _, family, old, new = line.rstrip("\n").split("\t")
                assert old != new
                x, y = ordered(old), ordered(new)
                counts[family] += 1
                if x != y:
                    n = next((j for j,(a,b) in enumerate(zip(x,y)) if a != b), min(len(x),len(y)))
                    print(i,key,family,x[max(0,n-30):n+55],y[max(0,n-30):n+55])
                    diffs.append(family)
            elif op == "compare" and args[0] == "1" and key in earlier[i % 3]:
                mask = int(args[1])
                assert mask & 77 == 77
                assert (not mask & 2) == bool(counts["input"])
                assert (not mask & 16) == bool(counts["output"])
                assert (not mask & 32) == bool(sum(counts.values())-counts["input"]-counts["output"])
                assert set(counts) <= {"input","output","local","arguments"}, counts
                records.append(dict(file=i,module=module,start=start,end=end,mask=mask,
                                    **{k:counts[k] for k in ("input","output","local","arguments")},
                                    remaining=len(diffs)))
    assert Counter(r["file"] for r in records) == {1:301,3:301,4:301,5:110}
    write(folder/"order.csv",records)


def check(folder):
    assert ordered('X { entries: {(4, "x"): [1, 2], (1, "y"): 0} }') == 'X { entries: {(1, "y"): 0, (4, "x"): [1, 2]} }'
    assert ordered('X { bodies: {"b": [3, 1], "a": 0} }') != 'X { bodies: {"a": 0, "b": [1, 3]} }'
    with (folder/"order.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == len({tuple(r[k] for k in ("file","module","start","end")) for r in rows}) == 1013
    for i in (1,3,4,5):
        rs = [r for r in rows if int(r["file"]) == i]
        assert len(rs) == (110 if i == 5 else 301)
        assert all(int(r["remaining"]) == 0 for r in rs)
        print(i,len(rs),sum(r["mask"]!="127" for r in rs),
              {k:sum(int(r[k]) for r in rs) for k in ("input","output","local","arguments","remaining")})


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    if (folder/"detail.events").exists():
        summarize(folder)
    check(folder)
