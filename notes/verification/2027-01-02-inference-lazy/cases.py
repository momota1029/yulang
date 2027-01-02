"""Extra closed record fixtures. Put these alongside programs.py's corpus."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
for width in (4, 32, 128):
    keys = [f"v{i:03}" for i in range(width)]
    middle = width // 2
    record = ", ".join(f"{k}: {'x' if i == middle else i}" for i, k in enumerate(keys))
    for mode in ("read", "whole"):
        tail = "." + keys[middle] if mode == "read" else ""
        uses = [f"our read{i} x = make(x){tail}" for i in range(48)]
        (out / f"{mode}{width}.yu").write_text(
            f"my make x = {{{record}}}\n" + "\n".join(uses) + "\n")

fixtures = {
    "named": """my make x = {a:x,b:true}
our read () = make(x=7).a
read ()
""",
    "later": """my make x = {a:x,b:true,c:42}
our read x = (make(x).a, {nested:make(x),flag:false}, [x])
(read 7,read true)
""",
    "first": """my make x = {a:x,b:true,c:42}
our read x = make(x).a
our whole x = make(x)
(read 7, read "s", whole false)
""",
    "last": """my make x = {a:1,b:true,c:x}
our read x = make(x).c
(read 7, read "s")
""",
    "multiple": """my make x = {a:1,b:2,c:3,d:true}
our read x = (make(x).a,make(x).d,make(x).b,make(x).c)
read 1
""",
    "spread": """my make x = {a:x,b:true}
our read x =
    my r = make x
    my copy = {..r,b:1}
    (r.a,copy.b)
read 7
""",
    "escape": """my make x = {a:x,b:true}
our read x =
    my r = make x
    (r.a,r)
read 7
""",
    "alias": """my make x = {a:1,b:true,c:x}
our read x =
    my r = make x
    (r.a, r.c)
read 7
""",
    "effect": """act ask:
    our get: () -> int
my make x = {a:x,b:ask::get()}
our read () = make(7).a
""",
    "bad": """my need(x:int) = x
my make x = {a:x,b:need true}
our read () = make(7).a
""",
    "bad_read": """my make x = {a:x,b:true}
our read(x: int): str = make(x).a
""",
    "missing": """my make x = {a:x,b:true}
our read x = make(x).c
read 7
""",
    "list": """my make x = {a:x,b:[x],c:true}
our read x = make(x).a
read 7
""",
    "branches": """my make x = if x: {a:1,b:true} else: {a:2,b:false}
our read x = make(x).a
(read true, read false)
""",
}
for case, src in fixtures.items():
    (out / f"trial_{case}.yu").write_text(src)

# Many readers in ONE binding, all pending calls in one expansion wave.
head = (out / "read128.yu").read_text().splitlines()[0]
for copies in (31, 32, 33):
    body = ", ".join(["make(x).v064"] * copies)
    (out / f"limit{copies}.yu").write_text(f"{head}\nour read x = ({body})\n")

# Vary declaration order, the retained key, reuse and surrounding structure.
for width in (2, 3, 7, 16, 33):
    for keep in sorted({0, width // 2, width - 1}):
        for kind, result in enumerate(["x", "true", '"s"', "if x: 1 else: 2"]):
            order = list(reversed(range(width)))
            record = ", ".join(f"f{i:02}: {result if i == keep else i}" for i in order)
            call = f"make(x).f{keep:02}"
            src = (f"my make x = {{{record}}}\n"
                   f"our read x = ({call}, make(x), [{call}], make(x).f00)\n"
                   "our full x = make(x)\n(read true, read false)\n")
            (out / f"mix_{width}_{keep}_{kind}.yu").write_text(src)

# Values around the single-wave expansion budget with varied retained ranks.
for width in (63, 100, 127, 129, 255, 256, 257):
    for keep in (0, width - 1):
        record = ", ".join(f"f{i:03}: {'x' if i == keep else i}" for i in range(width))
        for copies in range(4096 // width - 1, 4096 // width + 2):
            body = ", ".join([f"make(x).f{keep:03}"] * copies)
            (out / f"mix_edge_{width}_{keep}_{copies}.yu").write_text(
                f"my make x = {{{record}}}\nour read x = ({body})\n")
