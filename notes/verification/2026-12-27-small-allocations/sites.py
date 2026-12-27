"""Attribute a cursor allocation to the closest visible yu_core or yu_syntax frame."""

from collections import Counter
from pathlib import Path
import subprocess
import sys


def sites(binary, path, *, single=False):
    lines = Path(path).read_text().splitlines()
    label, hits, _ = lines[0].split()
    assert label == "cursors"
    groups = [line.split()[1:] for line in lines if line.startswith("stack ")]
    pcs = sorted({pc for _, *stack in groups for pc in stack})
    result = subprocess.run(
        ["addr2line", "-Cf", "-e", binary],
        input="\n".join(pcs) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    names = dict(zip(pcs, result.stdout.splitlines()[::2], strict=True))
    counts = Counter()
    for n, *stack in groups:
        frames = (
            names[pc] for pc in stack
            if names[pc].lstrip("<").startswith(("yu_core::", "yu_syntax::"))
        )
        site = next(frames, "unresolved")
        if single:
            if site != "yu_core::effect::nominal::syntax::script::single":
                continue
            site = next(frames, "unresolved")
        counts[site] += int(n)
    if not single:
        assert sum(counts.values()) == int(hits)
    for site, count in counts.most_common():
        print(f"{count}\t{site}")


if __name__ == "__main__":
    sites(*sys.argv[1:3], single="--single" in sys.argv[3:])
