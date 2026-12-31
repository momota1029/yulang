"""Order whole functions used by two register programs. PCs are ELF offsets."""
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1])
trace = root / "trace-base"
entry, = (int(line.split()[0], 16) for line in (trace / "symbols").read_text().splitlines()
          if line.endswith("::Program>::invoke"))
syms = {}
raw = subprocess.check_output(["nm", "-Sn", "--defined-only", root / "run-cold-base"], text=True)
for row in raw.splitlines():
    fields = row.split(maxsplit=3)
    if len(fields) == 4 and fields[2] in "Tt" and int(fields[1], 16):
        start = int(fields[0], 16)
        syms[start] = int(fields[1], 16), fields[3]
starts = sorted(syms)
counts = Counter()
for name in ["init", "border"]:
    exe = child = invoke = False
    used = set()
    for line in (trace / (name + ".ir")).read_text().splitlines():
        if line.startswith("ob="):
            exe = "/run-cold-" in line
        if line.startswith("fn="):
            invoke = line.endswith("::Program>::invoke")
            child = False
        if line.startswith("calls="):
            child = True
        if line.startswith("0x"):
            if exe and not child and int(line.split()[2]):
                pc = int(line.split()[0], 16)
                if invoke:
                    assert entry <= pc < entry + syms[entry][0]
                start = starts[bisect_right(starts, pc) - 1]
                if start <= pc < start + syms[start][0]:
                    used.add(start)
            child = False
    assert entry in used and len(used) > 10
    counts.update(used)
for start in sorted(counts, key=lambda s: (-counts[s], s)):
    print(syms[start][1])
