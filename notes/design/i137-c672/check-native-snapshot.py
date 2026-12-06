#!/usr/bin/env python3
"""Check native recorder output against exact fixture bytes, not its provenance."""
from pathlib import Path
import hashlib
import re
import sys

EXPECT = dict([
    ("entry.yu", True), ("no-call.yu", False), ("utf8-prefix.yu", True),
    ("unselectable.yu", True), ("extra-space.yu", True),
    ("line-comment.yu", False), ("open-block-comment.yu", False),
    ("reserved-argument.yu", False),
])
RANGE3 = re.compile(r"Some\(\[(\d+)\.\.(\d+), (\d+)\.\.(\d+), (\d+)\.\.(\d+)\]\)")
MAYBE = re.compile(r"Some\((\d+)\)")
BOOL = {"true": True, "false": False}

def maybe(s):
    if s == "None":
        return None
    m = MAYBE.fullmatch(s)
    if not m:
        raise ValueError(f"invalid optional ordinal {s!r}")
    return int(m[1])

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def raw_extents(raw, lo, hi):
    line = raw[lo:hi]
    marker = line.find(b"= (")
    if marker < 0:
        raise ValueError("shape claimed but independently nominated receiver opener is absent")
    start = marker + 2
    receiver_close = line.index(b").", start)
    field_start = receiver_close + 1
    argument_gap = line.index(b" (", field_start)
    return [lo+start, lo+field_start, lo+field_start, lo+argument_gap, lo+argument_gap+1, hi]

def validate_section(lines, raw, expected):
    tag, name, length, lo, hi = lines[0]
    if tag != "BEGIN" or lines[-1] != ["END", name] or not raw.endswith(b"\n"):
        raise ValueError("section framing")
    lo, hi, length = int(lo), int(hi), int(length)
    if (length, lo, hi) != (len(raw), raw[:-1].rfind(b"\n")+1, len(raw)-1):
        raise ValueError(f"{name}: not the exact physical terminal line")
    tag, raw_count = lines[1]
    if tag != "ROOT-COUNT" or int(raw_count) < 0:
        raise ValueError(f"{name}: missing complete root count")
    rows = iter(lines[2:-1])
    marked, total, previous_hi = [], 0, 0
    for first in rows:
        if first[0] != "ROOT":
            break
        _, ix, kind, start, end, mark = first
        start, end = int(start), int(end)
        if int(ix) != total or not previous_hi <= start <= end <= length:
            raise ValueError(f"{name}: root ordinals/ranges are not an ordered full-list projection")
        previous_hi = end
        if BOOL[mark]:
            if kind != "BindingStatement" or not start <= lo < end or raw[lo:lo+2] != b"my":
                raise ValueError(f"{name}: marked owner does not contain the original anchor")
            marked.append(total)
        total += 1
    else:
        raise ValueError(f"{name}: missing shape")
    kind, ordinal, spans, markers = first
    if kind != "SHAPE" or total != int(raw_count) or len(marked) != int(markers):
        raise ValueError(f"{name}: wrong shape count")
    natural = marked[0] if len(marked) == 1 else None
    if maybe(ordinal) != natural:
        raise ValueError(f"{name}: owner was not selected from this exact root list")
    if spans != "None":
        m = RANGE3.fullmatch(spans)
        if not m or natural is None or list(map(int,m.groups())) != raw_extents(raw,lo,hi):
            raise ValueError(f"{name}: exact three physical intervals disagree")
    next_row = next(rows)
    if next_row[0] == "UNKNOWN":
        if list(rows):
            raise ValueError(f"{name}: unknown projection contains result rows")
        return name, "unknown"
    if len(next_row) != 2 or next_row[0] != "RECOVERY-COUNT" or int(next_row[1]) < 0:
        raise ValueError(f"{name}: missing complete count")
    blocked = False
    prior_ord = -1
    for index in range(int(next_row[1])):
        tag, number, global_ord, rkind, start, end, owner, touch, path = next(rows)
        global_ord, start, end = int(global_ord), int(start), int(end)
        own = maybe(owner)
        if tag != "RECOVERY" or int(number) != index or global_ord <= prior_ord or not 0 <= start <= end <= length:
            raise ValueError(f"{name}: incomplete, unordered or out-of-range recovery vector")
        if (own is not None and own >= total) or rkind not in {"Missing","Invalid","RawError"} or not path.startswith("["):
            raise ValueError(f"{name}: malformed recovery identity")
        prior_ord = global_ord
        physical = (lo <= start <= hi) if start == end else (start < hi and lo < end)
        if BOOL[touch] != physical:
            raise ValueError(f"{name}: recovery geometry disagrees")
        blocked |= physical or (natural is not None and natural == own)
    outcome = next(rows)
    shape = (natural is not None and spans != "None")
    if outcome != ["CONDITIONS",str(shape).lower(),str(not blocked).lower()] or list(rows):
        raise ValueError(f"{name}: result inconsistent with complete reported facts")
    observed = shape and not blocked
    return name, ("matches" if observed == expected else "counterexample")

def main(argv):
    if len(argv) != 4:
        raise SystemExit("pass the native stdout and the exact C650/C651 fixture directories")
    transcript, old, variants = map(Path, argv[1:])
    manifest = {}
    for line in Path(__file__).with_name("rust-audit-pinned-files.tsv").read_text().splitlines():
        sha,path = line.split("\t")
        if path.endswith(".yu"):
            manifest[Path(path).name] = sha
    lines = [row.split("\t") for row in transcript.read_text().splitlines()]
    verdicts = {}
    while lines:
        if lines[0][0] != "BEGIN":
            raise ValueError("unexpected transcript line outside a section")
        name = lines[0][1]
        if name not in EXPECT or name in verdicts:
            raise ValueError("unknown or duplicate original")
        end = lines.index(["END",name])
        raw = ((old if name == "entry.yu" else variants)/name).read_bytes()
        if git_blob(raw) != manifest[name]:
            raise ValueError(f"{name}: changed source fixture")
        key, outcome = validate_section(lines[:end+1],raw,EXPECT[name])
        print(f"{key}: {outcome}")
        verdicts[key] = outcome
        lines = lines[end+1:]
    if len(verdicts) != len(EXPECT):
        raise ValueError("missing separately pinned original fixtures")
    if any(x == "counterexample" for x in verdicts.values()):
        return 2
    if any(x == "unknown" for x in verdicts.values()):
        return 77
    return 0

if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
