"""Group self costs of machine instructions, excluding nested calls."""
from collections import Counter
from pathlib import Path
import re
import sys

totals = Counter()
nested = False
for line in Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("summary:"):
        total = int(line.split()[1])
    elif line.startswith("fn="):
        name = line.split("=", 1)[1]
        key = re.sub(r"^.*::machine::Machine<false>>::", "", name).split("::<")[0]
        nested = False
    elif line.startswith("calls="):
        nested = True
    elif line and line[0].isdigit():
        if not nested:
            totals[key] += int(line.split()[-1])
        nested = False
assert total > 0 and abs(total - sum(totals.values())) < 5
print("self_ir", "function", sep="\t")
print(total, "total", sep="\t")
for key, count in totals.most_common(18):
    print(count, key, sep="\t")
