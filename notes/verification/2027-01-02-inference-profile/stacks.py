"""Decode the private Linux x86_64 samples and resolve executable PCs offline."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys


def records(p, run):
    data = memoryview((p / f"{run}.bin").read_bytes()).cast("Q")
    base = int((p / f"{run}.base").read_text())
    i = 0
    while i < len(data):
        tag, n, status = data[i:i+3]
        window, case = divmod(tag & 65535, 100)
        assert 0 < n <= 2048 and status in (0, 1, 2)
        assert 1 <= case <= 43 and window <= 3
        assert (tag >> 16) == 0 or run == "marked"
        yield window, case, status, tag >> 16, [pc-base for pc in data[i+3:i+3+n]]
        i += n + 3
    assert i == len(data)


def source(path):
    path = re.sub(r" \(discriminator \d+\)$", "", path)
    if "/crates/" in path:
        return "crates/" + path.split("/crates/", 1)[-1]
    return re.sub(r"^.*?/(?:registry/src/[^/]+|rustc/[^/]+|bench)/", "", path)


def symbols(p, run, pcs):
    exe = p / "bench" / run
    elf = subprocess.check_output(["readelf", "-Wl", exe], text=True)
    ranges = [(int(s[2], 16), int(s[2], 16) + int(s[4], 16))
              for s in map(str.split, elf.splitlines()) if s and s[0] == "LOAD" and "E" in s]
    assert ranges
    target = sorted(x for x in pcs if any(a <= x < b for a, b in ranges))
    result = {}
    text = subprocess.check_output(
        ["addr2line", "-afiC", "-e", exe],
        input="".join(f"{x:x}\n" for x in target), text=True)
    lines = iter(text.splitlines())
    for line in lines:
        if re.fullmatch(r"0x[0-9a-f]+", line):
            frames = result[int(line, 16)] = []
        else:
            frames.append((line, source(next(lines))))
    assert sorted(result) == target and all(result.values())
    return result


def decode(p, run):
    counts = Counter()
    addresses = set()
    for window, case, status, flags, stack in records(p, run):
        counts[window, status] += 1
        addresses.update(stack)
    print(run, counts, "unique PCs", len(addresses), flush=True)
    if run != "plain":
        with (p / (run + ".json")).open("w") as f:
            json.dump(symbols(p, run, addresses), f)


if __name__ == "__main__":
    decode(Path(sys.argv[1]), sys.argv[2])
