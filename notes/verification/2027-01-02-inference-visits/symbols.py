"""Count sampled instruction pointers in the combined candidate."""
from collections import Counter
from pathlib import Path
import re
import struct
import subprocess
import sys

p = Path(sys.argv[1])
base = int((p / "address").read_text())
pcs = [pc - base for pc, in struct.iter_unpack("<Q", (p / "pcs").read_bytes())]
offsets = set(pc for pc in pcs if 0 <= pc < 200_000_000)
names = subprocess.check_output(
    ["addr2line", "-fC", "-e", p / "profile/final"],
    input="".join(f"{pc:x}\n" for pc in offsets), text=True,
).splitlines()[::2]
mapping = dict(zip(offsets, names, strict=True))
hits = Counter(mapping.get(pc, "outside executable") for pc in pcs)
print(len(pcs), "samples")
for name, n in hits.most_common(50):
    name = re.sub(r"::h[0-9a-f]{16}$", "", name)
    name = name.replace("yu_core::effect::nominal::syntax::", "").replace("script::rows::", "")
    print(f"{n:4d} {n/len(pcs):6.2%} {name[:160]}")
