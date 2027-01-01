"""Independent sequential oracle for local handler, loop, reply and fold."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir()
header = """act ask:
    our get: int -> int
my walk n k a b = if n == 0: k b else: walk (n-1) k (a+n) (b+a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> walk 64 k x 5
    v -> v * 100
"""


def row(i):
    a, b = i, 5
    for n in range(64, 0, -1):
        a, b = a+n, b+a
    return b


def write(name, code, answer, body=header):
    (out / f"{name}.yu").write_text(body + code + "\n")
    (out / f"{name}.out").write_text(f"{answer}\n")


def replies(xs):
    return [2*row(i)+1 for i in xs]


add = r".fold 0: \s i -> s + one i"
for n in (32, 63, 64, 4096):
    write(f"rows{n}", f"say: (0..<{n})" + add, sum(replies(range(n))))
write("negative", r"say: ((-1024)..<0).fold 7: \s i -> s - one i",
      7 - sum(replies(range(-1024, 0))))

xs = [(i * 31) % 113 - 64 for i in range(512)]
for name, numbers in (("mixed", xs), ("equal", [-5]*512)):
    src = f"my xs = {numbers}\n"
    expected = sum(replies(numbers))
    write(f"fold_{name}", src + "say: xs" + add, expected)
    write(f"map_{name}", src + "my ys = xs.map one\n" + r"say: ys.fold 0: \s i -> s + i",
          expected)

total = 9
for answer in replies(xs[17:408]):
    total = answer - total
write("offset", f"my xs = {xs}\n" + r"say: (17..<408).fold 9: \s i -> one xs[i] - s", total)

# Both endpoints take the ordinary branch. Exactly one interior item differs.
write("interior", "say: (0..<512)" + add,
      sum(19 if i == 64 else 2*row(i)+1 for i in range(512)),
      header.replace("k b else:", f"(if b == {row(64)}: k 9 else: k b) else:"))
write("quadratic", "say: (0..<512)" + add, sum(row(i)*i+1 for i in range(512)),
      header.replace("i * 2", "i * i"))

# Below and at the revised cutoff, and a concrete branch with two depths.
for n in (7, 8):
    write(f"rows{n}", f"say: (0..<{n})" + add, sum(replies(range(n))))
split = """act ask:
    our get: int -> int
my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k (x+10) else: ping (n-1) k (x+2)
my one i =
    my steps = if i > 127: 23 else: 1
    catch (ask::get i + steps):
        ask::get x, k -> ping steps k x
        v -> v * 100
"""
values = []
fixed = []
for i in range(512):
    n = 23 if i > 127 else 1
    x = i
    for j in range(n):
        x += j%2+1
    values.append(x+10*(n%2)+n)
    fixed.append(2*n)
write("segments", "say: (0..<512)" + add, sum(values), split)
write("selected", "say: (0..<512)" + add, sum(fixed), split.replace("ping steps k x", "k steps"))
