"""Independent checks of the four authored fixture buffers, not a Lean proof."""
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent / "fixtures"
checks = {
    "producer-entry.yu": (574, [
        (501, 522, b"my j(k: e) = {n: j k}"),
        (524, 542, b"my a = [e::t].p ()"),
        (327, 337, b"list 'a::a"),
        (44, 45, b"e"), (85, 87, b'""'),
        (113, 114, b"e"), (154, 156, b'""'),
        (543, 573, b'my b = ({w: \\z -> "ok"}).v (x)'),
        (571, 572, b"x"),
    ]),
    "producer-child.yu": (48, [(9, 10, b"V"), (39, 40, b"v"), (45, 47, b'""')]),
    "bare-nominal-entry.yu": (221, [(8, 18, b"enum e = t"), (20, 37, b"struct Z { w: e }")]),
    "where-closed-child.yu": (63, [(29, 43, b"    where Q(E)")]),
    "where-captured-child.yu": (64, [(29, 44, b"    where Q('a)")]),
    "where-row-child.yu": (64, [(29, 44, b"    where Q('r)")]),
    "other-companion-entry.yu": (246, [
        (8, 18, b"enum e = t"),
        (20, 62, b'struct Z { w: e } with:\n    our z.c u = ""'),
        (54, 55, b"c"), (60, 62, b'""'),
    ]),
}
for name, (size, windows) in checks.items():
    data = (root / name).read_bytes()
    assert len(data) == size
    print(f"{name}: {size} bytes, SHA-256 {sha256(data).hexdigest()}")
    for lo, hi, expected in windows:
        actual = data[lo:hi]
        assert actual == expected, (name, lo, hi, expected, actual)
        print(f"  PASS [{lo},{hi}) {actual!r}")
