"""Transfer across a hot scalar call, including misses and outer choices."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parent / "2026-12-29-column-scans"))
import balance

STEP = """act step:
    our next: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> run (k s) (s+1)
    v -> v+s
"""


def source(name, n):
    if name == "state":
        path = Path(os.environ["EXAMPLES"]) / "yu" / "state.yu"
        body, sep, _ = path.read_text().partition("my a0 = clock::now()")
        if not sep:
            raise ValueError(path)
        return body.removeprefix("use std::time::*\n"), f"state(countdown(), {n})", 0
    if name in ("read", "wide"):
        start = 1 if name == "read" else (1 << 63) - 2
        return STEP + """my loop n =
    my x = step::next()
    if n == 0: x
    else: loop(n-1)
""", f"run (loop {n}) {start}", 2*(start+n) + 1
    if name == "stack":
        return STEP + """my loop n = if n == 0: 0 else: step::next() + loop(n-1)
""", f"run (loop {n}) 1", n*(n+1)//2 + n + 1
    if name == "swap":
        a, b, total = 2, 10, 0
        for _ in range(n):
            total, a, b = total + a-b, b, a+1
        return """act step:
    our next: () -> int
my run (action: [step] _) a b = catch action:
    step::next(), k -> run (k (a-b)) b (a+1)
    v -> v+a*b
my loop n t = if n == 0: t else: loop (n-1) (t+step::next())
""", f"run (loop {n} 0) 2 10", total + a*b
    if name == "outer":
        return """act ask:
    our load: () -> int
""" + STEP + """my work n =
    my x=step::next()
    if n == 0: x
    else: x + ask::load() + work(n-1)
my outside (x:[ask] _) = catch x:
    ask::load(), k -> outside(k 10) + outside(k 20)
    v -> v
""", f"outside: run (work {n}) 1", (1 << n)*((n+1)*(n+2)//2 + 15*n + n+2)
    if name == "fork":
        return """act dice:
    our side: () -> bool
my both(x:[dice] _) = catch x:
    dice::side(), k -> both(k true)+both(k false)
my loop n = if n == 0: 1 else if dice::side(): loop(n-1) else: loop(n-1)
""", f"both: loop {n}", 1 << n
    if name == "plain":
        return """my loop i = if i == 0: i else: loop (i-1)
""", f"loop {n}", 0
    raise ValueError(name)


def prepare(folder, key, mode):
    name, length = key.split("-")
    body, call, answer = source(name, int(length))
    path = folder / (key + ".yu")
    path.write_text(body + f"say 0\nmy answer = {call}\nsay 1\nsay answer\n")
    out = path.with_suffix(".out")
    out.write_text(f"0\n1\n{answer}\n")
    return path, out

if __name__ == "__main__":
    balance.COUNT = 16
    if sys.argv[1] == "--inputs":
        for key in sys.argv[3:]:
            prepare(Path(sys.argv[2]), key, "prepared")
    elif len(sys.argv) == 2:
        balance.report(Path(sys.argv[1]))
    else:
        os.environ.update(YUAMI_CACHE="off", YULANG_CACHE="off")
        with TemporaryDirectory() as tmp:
            balance.measure(Path(tmp), list(map(Path, sys.argv[1:3])),
                            [("prepared", key) for key in sys.argv[3:]], prepare)
