"""Resolve user call chains. DSO offsets from perf are file offsets on Linux."""
import json
from pathlib import Path
import re
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
refs = Path("notes/verification/2027-01-02-inference-profile").resolve()
sys.path.insert(0, str(refs))
from stacks import symbols


def decode(exe, files):
    binary = d/exe
    lines = subprocess.check_output(["readelf", "-Wl", binary], text=True).splitlines()
    start, end, shift = [(int(s[1], 16), int(s[1], 16)+int(s[4], 16),
                          int(s[2], 16)-int(s[1], 16))
                         for s in map(str.split, lines) if s and s[0] == "LOAD" and "E" in s][0]
    addresses = set()
    stacks = {}
    for data in files:
        raw = subprocess.check_output(
            ["perf", "script", "--no-inline", "-i", data, "-F", "time,ip,dsoff,dso"],
            text=True)
        items = stacks[data.stem] = []
        for sample in raw.strip().split("\n\n"):
            header, *frames = sample.splitlines()
            assert re.fullmatch(r"\s*\d+\.\d+:\s*", header), header
            chain = []
            for line in frames:
                match = re.search(r"\((.*)\+0x([0-9a-f]+)\)\s*$", line)
                if not match:
                    chain.append("unknown")
                    continue
                lib = Path(match[1])
                offset = int(match[2], 16)
                if lib == binary:
                    # The sampled PC points to an instruction. Parent PCs
                    # point just beyond the call on x86-64.
                    assert start <= offset < end
                    pc = offset + shift - int(bool(chain))
                    addresses.add(pc)
                    chain.append(pc)
                else:
                    chain.append(lib.name)
            assert chain
            items.append(chain)
        print(data.name, len(items), "samples, max depth", max(map(len, items)), flush=True)
    print(exe, len(addresses), "distinct PCs", flush=True)
    assert len(addresses) > 100
    frames = symbols(d, exe, addresses)
    with (d/f"{exe}.json").open("w") as f:
        json.dump((stacks, frames), f)


(d/"bench").mkdir(exist_ok=True)
for name in ("yuami", "worker"):
    link = d/"bench"/name
    if not link.exists():
        link.symlink_to(d/name)
    files = sorted(f for pattern in (["*-writer.data"] if name == "worker" else
                                    ["*-cold-?.data", "*-same-?.data"]) for f in d.glob(pattern))
    assert len(files) == (2 if name == "worker" else 12), files
    decode(name, files)
