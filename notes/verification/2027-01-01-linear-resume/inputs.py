"""Direct replies, packets with another reader, and pre-existing linear transfers."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=False)
n = 4096
s = n * (n - 1) // 2
act = """act ask:
    our get: int -> int
"""
loop = f"say: (0..<{n}).fold 0: \\s i -> s + one i\n"


def write(name, body, answer):
    (out / (name + ".yu")).write_text(body + loop)
    (out / (name + ".out")).write_text(str(answer) + "\n")


def arm(name, expr, response, answer, pre=""):
    write(name, act + pre + f"""my one i = catch ({expr}):
    ask::get x, k -> {response}
    v -> v * 100
""", answer)


arm("identity", "ask::get i", "k x", s)
arm("suffix", "ask::get i + 1", "k x", s+n)
arm("computed", "ask::get i * 2", "k (x+3)", 2*s+6*n)
arm("deep", "go 8 i + 1", "k x", s+9*n,
    "my go n i = if n == 0: ask::get i else: 1 + go (n-1) i\n")
arm("prefix", "ask::get i + i", "k i", s*2)
arm("detached", "step i", "k 4", 4*n+s, "my step i = ask::get i + i\n")
arm("after", "ask::get i + 1", "k x + 1", s+2*n)
arm("double", "ask::get i + 1", "k x + k (x+1)", 2*s+3*n)
arm("escaped", "ask::get i + 1", "both k x", 2*s+3*n,
    "my both f x = f x + f (x+1)\n")
arm("stop", "ask::get i + 1", "x", s)
write("nested", act + """my twice i = ask::get i * 10 + ask::get i
my inner i = catch twice i:
    ask::get x, k -> k 3
    v -> v*100
my one i = catch inner i:
    ask::get x, k -> k 7
    v -> 999
""", 37*n)
write("forward", act + """my inner i = catch (ask::get i + 1):
    ask::get x, k if x < 0 -> k 0
my one i = catch inner i:
    ask::get x, k -> k x
""", s+n)
write("reinstall", act + """my h (x: [ask] int) = catch x:
    ask::get v, k -> h(k v)
my one i = h: ask::get i + 1
""", s+n)
write("pure", "my one i = i + 1\n", s+n)
