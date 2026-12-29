"""Classify original merge paths without changing either table."""
from collections import Counter
from pathlib import Path
import json
import sys

def table(side):
    shared, *fields = side.split()
    values = {}
    for entry in fields:
        port, top, key = entry.split(":")
        values[key] = (int(port), bool(int(top)))
    return shared == "S", values

def stats(path):
    c = Counter()
    for line in path.read_text().splitlines():
        if not line.startswith("SHAPES "):
            continue
        _, top_len, pair = line.split(maxsplit=2)
        (ls, left), (rs, right) = map(table, pair.split("|"))
        c["pairs"] += 1
        x = next(iter(left), "").startswith("i")
        y = next(iter(right), "").startswith("i")
        if x != y or x and len(left) != len(right):
            c["conflicts"] += 1
            continue
        if not left and not right:
            c["both_empty"] += 1
        if not left or not right:
            c["empty"] += 1
            continue
        c["tuples" if x else "records"] += 1
        c["equal"] += list(left) == list(right)
        c["singleton"] += len(left) == len(right) == 1
        c["top_table"] += int(top_len) != 0
        c["lookups"] += len(right)
        reuse = len(right) > len(left) and not rs
        if not int(top_len) and left.keys() == right.keys():
            c["zipped"] += len(right)
        elif reuse:
            c["new_lookups"] += len(left)
            c["new_insertions"] += len(left.keys() - right.keys())
        else:
            c["new_lookups"] += len(right)
        c["field_indices"] += len(right) if x else 0
        c["matched_positions"] += sum(a == b for a, b in zip(left, right))
        updates = {k: r for k, r in right.items()
                   if k not in left or r[1] and not left[k][1]}
        c["added"] += len(right.keys() - left.keys())
        c["edit"] += len(updates)
        if updates:
            if not reuse:
                c["new_copies"] += int(ls)
                c["new_copied_keys"] += len(left) if ls else 0
                c["new_insertions"] += len(updates)
            c["edited_pairs"] += 1
            c["moved_keys"] += len(updates) if not rs else 0
            c["copies"] += int(ls)
            c["copied_keys"] += len(left) if ls else 0
            c["reuse_right"] += left | updates == right
            c["right_unshared"] += not rs
            c["right_covers_left"] += left.keys() <= right.keys()
            c["singleton_right"] += len(right) == 1
    print(json.dumps(dict(task=path.name.split("-")[0], **c)))

for path in sys.argv[1:]:
    stats(Path(path))
