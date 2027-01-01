"""Independent integer oracles. The large decimal output is checked separately."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
out = root / "powers"
out.mkdir()
large = root / "large"
large.mkdir()
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def case(name, src, answer, folder=out):
    (folder / f"{name}.yu").write_text(src + "\n")
    if answer is not None:
        (folder / f"{name}.out").write_text(f"{answer}\n")


fib = "my go n a b = if n == 0: a else: go (n-1) b (a+b)\n"
for n in (1024, 4096, 16384, 1000000):
    call = f"go {n} 0 1"
    folder = out
    if n == 1000000:
        a = None
        folder = large
    else:
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a+b
    case(f"digits{n}", fib + "say: " + call, a, folder)
    case(f"fib{n}", fib + f"say: if {call} > 0: 1 else: 0", 1, folder)

a, b = 7, -5
for _ in range(4099):
    a, b = b+1, a+2*b-3
case("pell", """my go a n b = if n == 0: b else: go (b+1) (n-1) (a+2*b-3)
say: go 7 4099 (-5)""", b)

a = 1
for _ in range(300):
    a = 1-2*a
case("exit", """act ask:
    our get: int -> int
my go a n = if n < 900: go (1-2*a) (n+3) else: ask::get (a+n)
say: catch (go 1 0 + 7):
    ask::get x, k -> k x + k (x+1)
    v -> 0""", (a+907)*2+1)
case("cancel", """my step n a b = if n > 0: step (n-1) b (a+1-1) else: b
say: step 1025 9223372036854775807 1""", 2**63-1)

for n in (64, 257, 1027, 65535):
    a, b = 11, 5
    for _ in range(n):
        a, b = b, b-a
    case(f"period{n}", f"""my go n a b = if n > 0: go (n-1) b (b-a) else: a
say: go {n} 11 5""", a)

for n in (1027, 4097):
    total = 0
    for i in range(64):
        a, b = i, 5
        for _ in range(n):
            a, b = b, -a
        total += 2*a+1
    case(f"shot{n}", f"""act ask:
    our get: int -> int
my go n a k b = if n == 0: k a else: go (n-1) b k (0-a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> go {n} x k 5
say: (0..<64).fold 0: \\s i -> s + one i""", total)

total = 0
for i in range(256):
    a, b = i, 5
    for _ in range(4097):
        a, b = b+2, a+1
    total += b
case("range", r"""my go n a b = if n == 0: b else: go (n-1) (b+2) (a+1)
say: (0..<256).fold 0: \s i -> s + go 4097 i 5""", total)

# A two-edge cycle with distinct exits. Each pair rotates once.
a, b = 3, 5
for _ in range(513):
    a, b = b, -a
case("mutual", """act ask:
    our get: int -> int
my ping n k a b = if n == 0: k a else: pong a b (n-1) k
my pong a b n k = if n == 0: k (b+10) else: ping (n-1) k b (0-a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> ping 1027 k x 5
say: one 3""", 2*(b+10)+1)

# A rapidly growing coefficient is invisible on the diagonal a == b.
case("diagonal", """my walk n a b = if n == 0: a else: walk (n-1) (1000000000*(a-b)-a) (0-b)
say: walk 32780 1 1""", 1)
