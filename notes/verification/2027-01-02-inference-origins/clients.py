"""Check colliding surface names in edited clients."""
from pathlib import Path
import sys
from collect import write

p = Path(sys.argv[1])
rows = []
labels = ("shared", "fresh", "changed", "removed", "shared")
for line in (p/"test.client.focus.events").read_text().splitlines():
    if line.startswith("case "):
        case = int(line.split()[-1])
        keys, names, reads = [], [], []
        empty, last, visited = set(), 0, 0
    elif line.startswith("op start "):
        step, prior, mask, group = map(int,line.split()[2:])
        assert step == 43 and mask == 23*prior and prior == int(case in (1, 2))
    elif line.startswith("op origin ") and " entry " in line:
        keys.append(int(line.split()[3]))
        names.append(line.split('"')[1].split()[-1])
    elif line.startswith("op visit "):
        visited += 1
    elif line.startswith('op name global "empty" '):
        assert " 1 Some(" in line
        empty.add(line.split('"')[3])
    elif line.startswith('op name global "last" '):
        assert line.endswith(" 0 None")
        last += 1
    elif line.startswith("op "):
        op = line.split()[1]
        if op.split("-")[-1] in ("value","tail","item","stored","demand","head"):
            reads.append(int(line.split()[2]))
        elif op == "binding":
            reads.append(int(line.split()[3]))
    elif line == "done":
        assert visited == 109 and len(empty)>1 and last>0
        assert not set(reads).intersection(keys)
        rows.append((case, labels[case], mask, " ".join(map(str,keys)), " ".join(names),
                     " ".join(sorted(empty)), last, len(reads), max(reads)))
assert len(rows)==5
write(p/"clients.csv","case program mask entry_keys names empty_targets last_misses reads largest_key",rows)
