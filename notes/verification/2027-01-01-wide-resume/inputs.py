"""Exact reference answers by iteration, with and without the effect."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
out = root / "wide"
out.mkdir(exist_ok=True)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def case(name, body, call, answer, suffix=""):
    source = f"""act ask:
    our get: int -> int
{body}
my one i = catch (ask::get i{suffix}):
    ask::get x, k -> {call}
    v -> 7
"""
    for prefix, expr, result in [("", "if one 0 > 0: 1 else: 0", int(answer > 0)),
                                 ("digits_", "one 0", answer)]:
        line = "say: "+expr+"\n"
        if name.startswith("pair") and not prefix:
            line = "my answer = one 0\nsay: if answer > 0: 1 else: 0\n"
        (out / (prefix+name+".yu")).write_text(source+line)
        (out / (prefix+name+".out")).write_text(str(result)+"\n")


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a, b


walk = "my walk n k a b = if n == 0: k a else: walk (n-1) k b (a+b)"
for n in (32, 64, 91, 92, 93, 255, 256, 1024, 4096, 16384):
    case(f"resume{n}", walk, f"walk {n} k x 1", fib(n)[0])

pair = """my ping n k a b = if n == 0: k a else: pong b (a+b) (n-1) k
my pong a b n k = if n == 0: k (b+10) else: ping (n-1) k b (a+b)"""
for n in (512, 513, 4097):
    a, b = fib(n)
    case(f"pair{n}", pair, f"ping {n} k x 1", 2*(b+10 if n%2 else a)+1, " * 2 + 1")

n = 4096
a, b = fib(n)
case("pending", "my walk k n a b = if n == 0: k b + a else: walk k (n-1) b (a+b)",
     f"walk k {n} x 1 + 4", b*2+1+a+4, " * 2 + 1")
case("wide_stop", "my walk n a k = if n == 0: a else: walk (n-1) (2*a+1) k",
     f"walk {n} x k", (1 << n)-1, " + 1")
a, b, c = 0, 0, 1
x, y = 0, 7
for j in range(n, 0, -1):
    a, b, c = b, c, a+b+c
    x, y = y+2, -x-3*y+j
case("cubic", "my walk n a k b c = if n == 0: k c else: walk (n-1) b k c (a+b+c)",
     f"walk {n} x k 0 1", c*2+1, " * 2 + 1")
case("signed", "my walk a b k n = if n > 0: walk (b+2) (0-a-3*b+n) k (n-1) else: k a",
     f"walk x 7 k {n}", x*2+1, " * 2 + 1")
a = 1
for _ in range(31):
    a = 8*a+1
case("grow31", "my walk k a n = if n > 0: walk k (8*a+1) (n-1) else: k a",
     "walk k 1 31", a+5, " + 5")
assert len(list(out.glob("*.yu"))) == 36

# Compare the last large case to the previous independent million-step driver.
large = root / (sys.argv[2] if len(sys.argv) > 2 else "large")
large.mkdir(exist_ok=True)
source = (out/"digits_resume16384.yu").read_text().replace("16384", "1000000")
(large/"million.yu").write_text(source)
(large/"check_million.yu").write_text(source.replace("say: one 0","say: if one 0 > 0: 1 else: 0"))
(large/"check_million.out").write_text("1\n")
