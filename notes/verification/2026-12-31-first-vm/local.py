"""How much of the local plan builder ran on the very first VM entry?"""
from pathlib import Path
import sys

print("case", "builder_ir", "builder_lines64", sep="\t")
for source in sorted(Path(sys.argv[1]).glob("*.ir")):
    nested = local = False
    counts = 0
    lines = set()
    for row in source.read_text().splitlines():
        if row.startswith("fn="):
            local = "::machine::lanes::stateful::lower::" in row
            nested = False
        elif row.startswith("calls="):
            nested = True
        elif row.startswith("0x"):
            pc, _, n = row.split()
            if local and not nested and int(n):
                counts += int(n)
                lines.add(int(pc, 16)//64)
            nested = False
    print(source.stem, counts, len(lines), sep="\t")
