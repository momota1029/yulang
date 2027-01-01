"""Conditional and recursive uses of a shallow continuation, with independent answers."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=False)
n = 1024


def resume(x):
    return 2*x + 1


def case(name, answer, helper="", arm="send k x", local=""):
    pre = helper + "\n" if helper else ""
    setup = "    " + local + "\n" if local else ""
    source = f"""act ask:
    our get: int -> int
{pre}my one i =
{setup}    catch (ask::get i * 2 + 1):
        ask::get x, k -> {arm}
        v -> v * 100
say: (0..<{n}).fold 0: \\s i -> s + one i
"""
    (out / ("r_" + name + ".yu")).write_text(source)
    (out / ("r_" + name + ".out")).write_text(f"{sum(map(answer, range(n)))}\n")


# Same branch in the arm and in a helper. Exactly one callback in either case.
def split(x):
    return resume(x) if x < 512 else resume(x+3)


branch = "if x < 512: k x else: k (x+3)"
case("arm", split, arm=branch)
case("branch", split, "my send k x = " + branch)
case("stop", lambda x: 7 if x < 512 else resume(x),
     "my send k x = if x < 512: 7 else: k x")
case("prefix", lambda x: resume(abs(3*x-1200)),
     """my send k x =
    my delta = 3*x - 1200
    if delta < 0: k (0-delta) else: k delta""")
case("fork", split, """my same k x = k x
my adjust x k = k (x+3)
my send k x = if x < 512: same k x else: adjust x k""")
case("capture", lambda x: resume(2*x) if x < 512 else resume(x+2),
     local="my send k x = if x < 512: k (x+i) else: k (i+2)")
case("choice", lambda x: split(x) if x < 768 else resume(x*2),
     "my branch k x = " + branch + "\nmy twice k x = k (x*2)",
     local="my send = if i < 768: branch else: twice")

count = "my send k x n = if n == 0: k x else: send k (x+1) (n-1)"
case("count8", lambda x: resume(x+8), count, "send k x 8")
case("count48", lambda x: resume(x+48), count, "send k x 48")
case("sum", lambda x: resume(x+136),
     "my send n k x = if n == 0: k x else: send (n-1) k (x+n)", "send 16 k x")
case("mutual", lambda x: resume(x+12) if x < 512 else resume(x+23),
     """my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k (x+10) else: ping (n-1) k (x+2)""",
     "ping steps k x", "my steps = if i < 512: 8 else: 9")

# The extra reader occurs on only 16 of the 1,024 paths.
def occasional(x):
    return resume(x) + (resume(x+1) if x < 16 else 0)


case("mixed", occasional, "my send k x = if x < 16: k x + k (x+1) else: k x")
case("recursive_mixed", occasional,
     """my send k x n =
    if n == 0: if x < 16: k x + k (x+1) else: k x
    else: send k x (n-1)""", "send k x 8")
