"""Independent raw-byte checks; not a parser, Lean proof, or runtime test."""
from pathlib import Path
import argparse
import hashlib

parser = argparse.ArgumentParser()
parser.add_argument("c656", type=Path, help="verified C656 fixture directory")
parser.add_argument("c657", type=Path, help="verified C657 fixture directory")
args = parser.parse_args()
active = (args.c656 / "ordinary-kept.yu").read_bytes()
child = (args.c656 / "ingress-public.yu").read_bytes()
pure = (args.c657 / "pure-entry.yu").read_bytes()
hidden = (args.c657 / "hidden.yu").read_bytes()
a = (args.c657 / "our-pub.yu").read_bytes()
b = (args.c657 / "pub-our.yu").read_bytes()
e = (args.c657 / "fallback-entry.yu").read_bytes()
h = (args.c657 / "fallback-child.yu").read_bytes()
assert len(active) == 567 and len(pure) == 565 and len(child) == 48
assert active.count(b"my f () = E::o()") == 1
assert active.replace(b"my f () = E::o()", b"my f () = true", 1) == pure
assert active[474:480] == b"E::o()" and pure[474:478] == b"true"
assert active[551:559] == pure[549:557] == b"{n: j a}"
assert hidden == child.replace(b"our impl", b"my impl", 1) and len(hidden) == 47
pub = child.replace(b"our impl", b"pub impl", 1)
assert a == child + b"\n" + pub and b == pub + b"\n" + child
assert len(a) == len(b) == 97
assert a[0:8] == b"our impl" and a[49:57] == b"pub impl"
assert b[0:8] == b"pub impl" and b[49:57] == b"our impl"
assert [a[j:j+2] for j in (24,73)] == [b"'r", b"'r"]
assert [b[j:j+2] for j in (24,73)] == [b"'r", b"'r"]
assert len(e) == 192 and len(h) == 48
assert e[161:191] == b'my b = ({w: \\z -> "ok"}).v (x)'
assert h[11:20] == b"({w: 'a})" and h[39:40] == b"v" and h[45:47] == b'""'
print("PASS raw bytes: callback replacement, both child orders, hidden prefix, fallback source windows")
for name, data in [("active", active), ("pure", pure), ("visible", child), ("hidden", hidden),
                   ("our-pub", a), ("pub-our", b), ("fallback-entry", e), ("fallback-child", h)]:
    print(name, len(data), hashlib.sha256(data).hexdigest())
