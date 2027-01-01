"""Reference values come from the individual integer updates in source order."""
from pathlib import Path
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(30000)
out = Path(sys.argv[1])
out.mkdir()
one = """act ask:
    our get: int -> int
my walk n k a b = if n == 0: k b else: walk (n-1) k (a+n) (b+a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> walk 64 k x 5
    v -> v * 100
"""
choice = """act ask:
    our get: int -> int
my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k (x+10) else: ping (n-1) k (x+2)
my one i =
    my steps = if i > 17: 23 else: 1
    catch (ask::get i + steps):
        ask::get x, k -> ping steps k x
        v -> v * 100
"""


def reply(i):
    a, b = i, 5
    for j in range(64, 0, -1):
        a, b = a+j, b+a
    return 2*b+1


def piece(i):
    n = 23 if i > 17 else 1
    x = i
    for j in range(n):
        x += 1+j%2
    return x+10*(n%2)+n


def write(name, n, expr, step, header="", first=0, seed=7, checksum=False):
    x = seed
    for i in range(first, first+n):
        x = step(x, i)
    src = header + rf"my result = (({first})..<{first+n}).fold {seed}: \s i -> {expr}" + "\n"
    if checksum:
        assert x >= 0
        x %= 1000003
        src += "say: std::int::mod result 1000003\n"
    else:
        src += "say: result\n"
    (out / (name+".yu")).write_text(src)
    (out / (name+".out")).write_text(str(x)+"\n")


for n in (7, 8, 32, 63, 64, 512, 4096, 16384):
    write(f"plain{n}", n, "3*s + i", lambda s,i: 3*s+i, checksum=True)
    write(f"local{n}", n, "3*s + one i", lambda s,i: 3*s+reply(i), one, checksum=True)
    if n >= 4096:
        write(f"digits_plain{n}", n, "3*s + i", lambda s,i: 3*s+i)
        write(f"digits_local{n}", n, "3*s + one i", lambda s,i: 3*s+reply(i), one)

write("right", 4096, "one i + s*3", lambda s,i: reply(i)+3*s, one, checksum=True)
write("reverse", 16384, "one i - s", lambda s,i: reply(i)-s, one)
write("affine", 4096, "7*i + s*3 + 5", lambda s,i: 7*i+3*s+5, checksum=True)
write("constant", 4096, "s*3", lambda s,i: 3*s, checksum=True)
write("stable", 16384, "2*s - i + 1", lambda s,i: 2*s-i+1, seed=0)
write("cut", 4096, "one i - s*3 + i", lambda s,i: piece(i)-3*s+i, choice, first=-51)
write("block_wide", 512, "one i * 2 + i - s*3", lambda s,i: 2*reply(i)+i-3*s, one,
      first=-29, seed=2**85+11)
write("block_cancel", 512, "s*3 + one i * 0", lambda s,i: s*3, one)
write("product", 512, "2*s + i*i", lambda s,i: 2*s+i*i)
write("block_twice", 512, "one i + s*2 + one i", lambda s,i: reply(i)+s*2+reply(i), one)
write("changed", 512, "s*2 + one (i+1)", lambda s,i: s*2+reply(i+1), one)

# Put the switch exactly at either end, and one item inside each end.
# These cases are for full-output checks only.
if len(sys.argv) == 3:
    out = Path(sys.argv[2])
    out.mkdir()
    for start in (-46, -45, 17, 18):
        for seed in (7, 2**85+11):
            for p in (-3, -1, 0, 1, 2, 5):
                for order in (0, 1):
                    name = f"edge_{start}_{seed}_{p}_{order}"
                    if order:
                        body = f"one i - s*({p}) + 2*i"
                        step = lambda s, i, p=p: piece(i)-s*p+2*i
                    else:
                        body = f"s*({p}) - one i + 2*i"
                        step = lambda s, i, p=p: s*p-piece(i)+2*i
                    write(name, 64, body, step, choice, first=start, seed=seed)
