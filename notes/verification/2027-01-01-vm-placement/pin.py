"""Reserve matching slots for functions that were live in the two training traces."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys


def decode(names):
    data = subprocess.check_output(["c++filt", "-i", "-s", "rust"],
                                   text=True, input="\n".join(names) + "\n")
    return data.splitlines()


def symbols(exe):
    rows = []
    data = subprocess.check_output(["nm", "-Sn", "--defined-only", exe], text=True)
    for row in data.splitlines():
        fields = row.split(maxsplit=3)
        if (len(fields) == 4 and fields[2] in "Tt" and int(fields[1], 16)
                and re.fullmatch(r"[a-zA-Z0-9_.]+", fields[3])):
            rows.append((fields[3], int(fields[0], 16), int(fields[1], 16)))
    names = decode([r[0] for r in rows])
    counts = Counter(names)
    return {n: r for n, r in zip(names, rows, strict=True) if counts[n] == 1}


def select(roots):
    binaries = [symbols(p / "run-cold-base") for p in roots]
    # Keep the original training order. Do not order by measured speedup.
    wanted = dict.fromkeys(n for p in roots for n in decode((p / "training").read_text().splitlines()))
    common = [n for n in wanted if all(n in table for table in binaries)]
    assert len(common) > 50
    for root, table in zip(roots, binaries):
        lines = ["SECTIONS {", "  .text : ALIGN(4096) {"]
        offset = 0
        for name in common:
            raw = table[name][0]
            lines += [f"    . = ADDR(.text) + {offset};", f"    *(.text.{raw})"]
            offset += (max(t[name][2] for t in binaries) + 63) // 64 * 64
        lines += [f"    . = ADDR(.text) + {offset};", "    *(.text .text.*)", "  }", "} INSERT BEFORE .init;"]
        (root / "pin.ld").write_text("\n".join(lines) + "\n")
    (roots[0].parent / "matched").write_text("\n".join(common) + "\n")
    print("matched", len(common), "candidates", len(wanted), "bytes", offset)


def report(roots, version):
    names = (roots[0].parent / "matched").read_text().splitlines()
    tables = [symbols(p / ("run-cold-" + version)) for p in roots]
    print("name", "before_pc", "after_pc", "before_size", "after_size", "same_page_offset", sep="\t")
    for name in names:
        (_, a, x), (_, b, y) = [t[name] for t in tables]
        print(name, hex(a), hex(b), x, y, int(a % 4096 == b % 4096), sep="\t")


if __name__ == "__main__":
    versions = [Path(sys.argv[1]) / name for name in ["before", "after"]]
    if len(sys.argv) == 2:
        select(versions)
    else:
        report(versions, sys.argv[2])
