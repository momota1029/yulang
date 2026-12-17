"""Exercise partial application, returned callbacks and caller-owned handlers."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import tempfile

PRELUDE = """act ask:
    our get: () -> int
our deep(x:[_] _) = catch x: ask::get(), k -> deep (k 7)
our read x = ask::get()
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> 30
our first f x = f
our second x f = f
our hide q = q 0
our hide2 q = expose (q 0)
our reveal (q: _ -> [_] _) = expose (q 0)
our id x = x
"""

DELAY = [
    "our delay f x = f",
    r"our delay f = \i -> f",
    r"our delay f = \i -> \x -> f x",
    r"our delay f = \i -> first f i",
]

# The middle column says whether inner itself grants permission. The final
# column supplies any remaining arguments before leaving the outer handler.
CALLER = [
    ("our inner f = ", False, "inner read"),
    ("our inner f x = ", False, "inner read 1"),
    ("our inner f = \\x -> ", False, "inner read 1"),
    ("our inner (f: _ -> [ask] _) = ", True, "inner read"),
    ("our inner (f: _ -> [_] _) = ", True, "inner read"),
]

# Only hide2 installs its own catch inside an additional denying boundary.
# hide returns before the catch, while reveal grants permission.
ROUTES = [
    ("expose (delay f 1)", True),
    ("expose (first (delay f 1) read)", True),
    ("expose (second read (delay f 1))", True),
    ("expose (delay (delay f 1) 1)", True),
    ("expose (hide (delay f))", True),
    ("hide2 (delay f)", False),
    ("reveal (delay f)", True),
    ("expose (id (delay f 1))", True),
    ("expose (delay (first f read) 1)", True),
    ("expose (first (second read (delay f 1)) read)", True),
    ("expose (id (second read (first (delay f 1) read)))", True),
]


def check(yulang, directory, replay):
    files = []
    successes = Counter()
    for delay, (use, allowed), (head, admitted, call) in product(DELAY, ROUTES, CALLER):
        text = f"{PRELUDE}{delay}\n{head}{use}\nour user() = {call}\nsay (deep user())\n"
        expected = "30\n" if admitted and allowed else "7\n"
        path = directory / f"case{len(files)}.yu"
        path.write_text(text, encoding="utf-8")
        files.append(path)
        result = subprocess.run(
            [yulang, "run", path], text=True, capture_output=True, timeout=10
        )
        if result.returncode or result.stdout != expected:
            raise SystemExit(f"{text}expected {expected!r}, got {result.stdout!r} {result.stderr}")
        successes[expected.strip()] += 1
    print(f"PASS {len(files)} calls {dict(successes)}", flush=True)
    if replay:
        root = Path(__file__).resolve().parents[2]
        subprocess.run([root / "lean/check-visibility.sh", *files], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=Path)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        check(args.yulang.resolve(), Path(folder), args.lean)
