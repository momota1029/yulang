"""Check the original sequence of PCs, including every fused instruction."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import csv
import struct
import sys

root = Path(sys.argv[1])
before, after = root / "access", root / "fused"
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow("case pcs fused_list fused_set dispatch longest_list longest_set skipped_selection entries pc_sha256".split())
for name in ("math","paper","rows","fit","tiers"):
    pc = before / (name+".pc")
    steps = [row.split()[1:] for row in (before / (name+".trace")).read_text().splitlines()[1:]]
    for file in before.glob(name+".*"):
        if file != pc:
            assert file.read_bytes() == (after / file.name).read_bytes(), file
    def joins(i, j):
        return i >= 0 and j == i+1 and steps[j][0] in ("List","Set") and steps[i][0] == steps[j][0]
    merged, longest = Counter(), Counter()
    last = -1
    width = skipped = entries = 0
    for (i,), (actual,) in zip(struct.iter_unpack("<I",pc.read_bytes()),
                                struct.iter_unpack("<I",(after/pc.name).read_bytes()),strict=True):
        assert i == actual & 0x7fffffff
        op = steps[i][0]
        adjacent = joins(last, i)
        select = op == "List" and steps[i][-1] == "select"
        assert bool(actual & 0x80000000) == (adjacent and not select), (name, last, i)
        if adjacent and select:
            skipped += 1
        if actual & 0x80000000:
            merged[op] += 1
            width += 1
        else:
            width = 1
            if last != i-1 and joins(i-1,i) and not select:
                entries += 1
        longest[op] = max(longest[op], width)
        last = i
    count = pc.stat().st_size//4
    writer.writerow([name,count,merged["List"],merged["Set"],count-merged.total(),longest["List"],
                     longest["Set"],skipped,entries,sha256(pc.read_bytes()).hexdigest()])
