"""Count executable instruction starts and the regions that contain them."""
from pathlib import Path
import sys

exe, path = map(Path, sys.argv[1:3])
active = child = False
pcs = set()
cost = 0
with path.open() as f:
    for row in f:
        if row.startswith("ob="):
            active = row.rstrip()[3:] == str(exe)
        if row.startswith("fn="):
            child = False
        if row.startswith("calls="):
            child = True
        if row.startswith("0x"):
            if active and not child:
                pc, _, ir = row.split()
                if int(ir):
                    cost += int(ir)
                    pcs.add(int(pc, 16))
            child = False
assert cost > 0
print(cost, len(pcs), len({x // 64 for x in pcs}), len({x // 4096 for x in pcs}), sep="\t")
