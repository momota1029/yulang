"""One shadow array per actual graph, until its buffer is cleared or dropped."""
import collections
import re
import sys

data = collections.defaultdict(lambda: [0]*15)
key = None
for line in sys.stdin:
    if line.startswith("CASE "):
        _, run, case = line.split()
        key = (int(run), int(case))
        assert key not in data
    if key and line.startswith("PORTS "):
        row = list(map(int, re.findall(r"\d+", line)))
        assert len(row) == 15
        for i, value in enumerate(row):
            data[key][i] += value

print("pass,case,new,cloned,columns,cloned_columns,forced,forced_clones,saved_columns,"
      "saved_other_scalar,saved_empty,aligned8,aligned16,aligned32")
def output(run, name, row):
    real, empty, atom, col, old, e, a, c, write, copywrite, ewrite, awrite, *blocks = row
    print(run, name, real+empty+atom+col, old+e+a+c, col, c, write, copywrite,
          col+c-write-copywrite, atom+a-awrite, empty+e-ewrite, *blocks, sep=",")

for run in (1, 2):
    for i in range(58):
        assert (run, i) in data
        name = i if i < 43 else ["read", "whole", "alias", "same", "copy"][(i-43)%5] + str([4,32,128][(i-43)//5])
        output(run, name, data[run,i])
    output(run, "corpus", list(map(sum, zip(*(data[run,i] for i in range(43))))))
