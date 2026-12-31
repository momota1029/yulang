"""Count only executed instruction start addresses in the main executable."""
from pathlib import Path
import sys

runs = [int(row.split()[1], 16) for row in Path("symbols").read_text().splitlines()
        if "::machine::Machine<false>>::run::<" in row]
assert runs
print("case", "all_ir", "exe_ir", "unique_pc", "lines64", "pages4k",
      "run_lines64", "run_copies", "run_bytes", sep="\t")
for arg in sys.argv[1:]:
    name = Path(arg).name
    exe = dispatch = child = False
    addrs, body = set(), set()
    total = instructions = 0
    for row in Path(name + ".ir").read_text().splitlines():
        if row.startswith("summary:"):
            total = int(row.split()[1])
        if row.startswith("ob="):
            exe = "/run-cold-" in row
        if row.startswith("fn="):
            dispatch = "::machine::Machine<false>>::run::<" in row
            child = False
        if row.startswith("calls="):
            child = True
        if row.startswith("0x"):
            pc, _, count = row.split()
            if exe and not child and int(count):
                instructions += int(count)
                addrs.add(int(pc, 16))
                if dispatch:
                    body.add(int(pc, 16) // 64)
            child = False
    assert 0 < instructions <= total and body, (name, instructions, total, len(body))
    print(name, total, instructions, len(addrs), len({p // 64 for p in addrs}),
          len({p // 4096 for p in addrs}), len(body), len(runs), sum(runs), sep="\t")
