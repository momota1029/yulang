"""Map Callgrind instruction addresses to offsets into this executable's RX image."""
from collections import Counter
from pathlib import Path
from subprocess import check_output
import random
import sys

loads = check_output(["readelf", "-lW", "lines"], text=True).splitlines()
[load] = [s.split() for s in loads if " R E " in s and "LOAD" in s]
base = int(load[2], 16) // 4096 * 4096
lo, hi = map(int, Path("image.txt").read_text().split())
pages = (hi-lo)//4096
assert base + pages*4096 == (int(load[2], 16) + int(load[5], 16) + 4095)//4096*4096

def trace(name):
    lines = set()
    core = set()
    entry = False
    own = False
    for row in Path(name+".ir").read_text().splitlines():
        if row.startswith("ob="):
            own = row[3:] == str(Path("lines").resolve())
        if row.startswith("fn="):
            entry = any(f in row for f in (
                "::machine::execute::<false>",
                "::machine::Machine<false>>::run::<",
                "::cps::Program>::run_with_args::<"))
        if own and row.startswith("0x") and int(row.split()[-1]):
            offset = int(row.split()[0], 16) - base
            assert 0 <= offset < hi-lo
            lines.add(offset//64*64)
            if entry:
                core.add(offset//64*64)
    assert core and core < lines
    return lines, core

print("case lines pages selected")
for name in "tiny init shared offset resume".split():
    hot, core = trace(name)
    need = core if sys.argv[1] == "entry" else hot
    counts = Counter(x//4096 for x in need)
    rng = random.Random(112)
    other = rng.sample(sorted(set(range(pages))-{x//4096 for x in hot}), len(counts))
    groups = []
    for p, q in zip(sorted(counts), other):
        pool = set(range(p*4096, (p+1)*4096, 64))
        n = min(counts[p], len(pool - hot))
        assert n
        visited = rng.sample(sorted(pool & need), n)
        unused = rng.sample(sorted(pool - hot), n)
        groups.extend((x, y, x+(q-p)*4096) for x,y in zip(visited, unused))
    rng.shuffle(groups)
    print(name, len(need), len(counts), len(groups))
    for arm, offsets in zip(["trace","page","remote"], zip(*groups)):
        assert len(set(offsets)) == len(groups)
        assert arm == "trace" or hot.isdisjoint(offsets)
        Path(name+"."+arm).write_text(" ".join(map(str, offsets))+"\n")
