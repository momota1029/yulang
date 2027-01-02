"""Compare the execution order, jumps and frame counts with the original VM."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import struct
import sys

root, out = map(Path, sys.argv[1:3])
variant = sys.argv[3]
assert variant in ("guard", "assignment")
with_head = int(variant == "assignment")
before, after = (root / ("access-" + name) for name in ("before", "after"))
inner, write, entry = (1 << i for i in (31, 30, 29))
mask = entry - 1


def record(path):
    text = path.with_suffix(".trace").read_text().splitlines()
    assert text[0] == f"session {len(text)-1}" and len(text) <= entry
    return [line.split()[1:] for line in text[1:]]


def check(case):
    a, b = before / case, after / case
    for f in before.glob(case + ".*"):
        if f.suffix in {".pdf", ".out"}:
            assert f.read_bytes() == (after / f.name).read_bytes(), f
    raw, active = record(a), record(b)
    plans = {}
    for pc, (op, x) in enumerate(zip(raw, active, strict=True)):
        if x[0] == "Chain":
            size = int(x[-1])
            assert size in (2, 3)
            tag = "Assign" if with_head else "Unless"
            assert op == [tag, *x[1:-1]]
            plans[pc] = [pc] if with_head else []
            current = pc + with_head
            for _ in range(size - with_head):
                guard, test, target = raw[current]
                target = int(target)
                assert guard == "Unless" and target > current
                _, to, condition, no, yes = raw[target]
                assert raw[target][0] == "Assign" and condition == test and no == "false"
                if plans[pc]:
                    assert raw[plans[pc][-1]][1] == test
                plans[pc].append(target)
                current = target + 1
        else:
            assert op == x, (case, pc)
    old = a.with_suffix(".pc").read_bytes()
    new = b.with_suffix(".pc").read_bytes()
    order = [n for n, in struct.iter_unpack("<I", old)]
    stream = [n for n, in struct.iter_unpack("<I", new)]
    pos = extra_head = extra_end = 0
    visited, taken = Counter(), Counter()
    pending = []
    for i, value in enumerate(stream):
        pc = value & mask
        if value & entry:
            assert pc in plans and not pending
            visited[len(plans[pc])] += 1
            if i + 1 < len(stream) and stream[i+1] & write:
                pending = plans[pc][with_head:][::-1]
                taken[len(plans[pc])] += 1
        elif value & write:
            assert pending.pop() == pc
        else:
            assert not pending
        # A plain Unless adjacent to a producer may already be consumed
        # by Stored::next_jump. This is the only allowed extra dispatch.
        current = value & (inner | mask)
        if pos < len(order) and order[pos] == current:
            pos += 1
            continue
        assert not with_head
        assert i and pos and raw[pc][0] == "Unless", (case, i, pc)
        assert order[pos-1] == pc - 1 and (stream[i-1] & mask) == pc - 1
        assert raw[pc-1][0] in ("Assign", "Binary") and raw[pc-1][1] == raw[pc][1]
        if value & entry:
            extra_head += 1
        else:
            assert stream[i-1] & write
            extra_end += 1
    assert pos == len(order) and not pending

    def jumps(file, pcs):
        for n, guard, h, c, ha, ca in struct.iter_unpack("<6I",file.with_suffix(".edges").read_bytes()):
            target = int(raw[guard][2])
            assert raw[guard][0] == "Unless"
            assert target == len(raw) or (pcs[n] & mask) == target
            yield guard, target, h, c, ha, ca

    count = 0
    for left, right in zip(jumps(a, order), jumps(b, stream), strict=True):
        assert left == right
        count += 1
    if with_head:
        assert a.with_suffix(".edges").read_bytes() == b.with_suffix(".edges").read_bytes()
    writes = sum((x-with_head)*n for x,n in taken.items())
    dispatch = sum(i < inner for i in order)
    remaining = sum(i < write for i in stream)
    assert dispatch - remaining == writes - extra_head - extra_end
    assert writes == sum(bool(n & write) for n in stream)
    print(case, dispatch, remaining, writes, extra_head, extra_end, taken)
    return [case, len(raw), len(plans), count, dispatch, remaining,
            visited[2], visited[3], taken[2], taken[3], writes, extra_head, extra_end,
            sha256(old).hexdigest(), sha256(new).hexdigest()]


with (out / "paths.csv").open("w") as f:
    writer = csv.writer(f, lineterminator="\n")
    writer.writerow(("case steps plans jumps dispatch remaining visits2 visits3 taken2 taken3 "
                     "writes head end before_sha256 after_sha256").split())
    for case in ("math", "paper", "rows", "fit", "tiers"):
        writer.writerow(check(case))
