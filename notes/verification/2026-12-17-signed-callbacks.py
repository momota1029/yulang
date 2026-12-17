"""Check callback ownership through nested argument and result arrows."""

import argparse
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

SHALLOW = """act ask:
    our get: () -> int
our outer(x:[_] _) = catch x: ask::get(), k -> outer (k 7)
our expose (f: _ -> [_] _) = catch (f 0): ask::get(), k -> k 30
our read i = ask::get()
"""

WRAPPERS = [
    "q",
    r"\x -> q x",
    r"\x -> \i -> q x i",
    r"\x -> \i -> (q (\j -> x j)) i",
    r"\x -> q (\j -> x j)",
    r"\x -> \i -> (\u -> q x u) i",
]

# Q is the callback supplied by user. A read supplied by h under its own
# handler can reach 30. A read passed as f must clear every extra boundary.
LOCAL = [
    ("our h q = expose (q read)", "h (wrap Q)"),
    ("our h q = expose (wrap q read)", "h Q"),
    ("our h q = expose (q read)\nour p q = h (wrap q)", "p Q"),
    ("our h q = expose (q read)\nour p q = h q", "p (wrap Q)"),
    ("our h q = expose (wrap q read)\nour p q = h (wrap q)", "p Q"),
    ("our h q = expose (q read)\nour p q = h (wrap q)", "p (wrap Q)"),
]
FORWARDED = [
    ("our h q f = expose (q f)", "h (wrap Q) read", False),
    ("our h q f = expose (wrap q f)", "h Q read", False),
    ("our h q f = expose (q f)\nour p q = h (wrap q) read", "p Q", False),
    ("our h q = expose (q read)\nour p q = h q", "p (wrap Q)", True),
    ("our h q f = expose (wrap q f)\nour p q f = h (wrap q) f", "p Q read", False),
]
for inner, outer in product([False, True], repeat=2):
    h = "our h q " + ("(f: _ -> [_] _)" if inner else "f") + " = expose (q f)"
    p = "our p q " + ("(f: _ -> [_] _)" if outer else "f") + " = h (wrap q) f"
    FORWARDED.append((h + "\n" + p, "p (wrap Q) read", inner and outer))


def single():
    clients = [
        (r"\x -> \i -> x i", True, 0),
        (r"\x -> x", True, 0),
        (r"\x -> \i -> ask::get()", False, 0),
        (r"\x -> read", False, 0),
        (r"\x -> \i -> x i + ask::get()", True, 7),
    ]
    for wrap, (client, uses_input, extra) in product(WRAPPERS, clients):
        paths = FORWARDED.copy()
        if not extra:
            paths.extend((h, call, True) for h, call in LOCAL)
        for defs, use, allowed in paths:
            call = use.replace("Q", f"({client})")
            src = f"our wrap q = {wrap}\n{defs}\nour user() = {call}"
            yield src, (30 if uses_input and allowed else 7) + extra

    # The first request uses expose. A second request after k returns
    # crosses the shallow handler and reaches outer, even on the same x.
    for maker, (client, expected) in product(
        [r"\i -> read", r"\i -> \j -> ask::get()", r"\i -> \j -> read j"],
        [
            (r"\x -> \i -> x i i", 30),
            (r"\x -> x 0", 30),
            (r"\x -> \i -> x 0 i", 30),
            (r"\x -> \i -> x 0 i + ask::get()", 37),
            (r"\x -> \i -> x 0 i + x 1 i", 37),
        ],
    ):
        yield f"our h q = expose (q ({maker}))\nour user() = h ({client})", expected


TWO = """act ask:
    our get: () -> int
act log:
    our get: () -> int
our run(a:int,b:int,x:[_] _) = catch x:
    ask::get(), k -> run(a,b,k a)
    log::get(), k -> run(a,b,k b)
    v -> v
our expose (f: _ -> [_] _) = run(30,40,f 0)
our read i = ask::get() * 100 + log::get()
"""

GRANTS = [
    ("q", 708),
    ("(q: _ -> [_] _)", 3040),
    ("(q: _ -> [ask] _)", 3008),
    ("(q: _ -> [log] _)", 740),
    ("(q: _ -> [ask,log] _)", 3040),
]


def paired():
    for param, remote in GRANTS:
        for body, client, expected in [
            ("q expose", r"\x -> x read", remote),
            ("q expose", r"\x -> x (\i -> ask::get() * 100 + log::get())", remote),
            ("expose (q 0)", r"\x -> read", remote),
            ("expose (q read)", r"\x -> x", 3040),
            ("expose (q read)", r"\x -> \i -> x i", 3040),
            (r"expose (q (\i -> read))", r"\x -> x 0", 3040),
            ("expose (q read)", r"\x -> \i -> x i + read 0", 3040 + remote),
            ("q expose 0", r"\x -> \j -> x read", remote),
        ]:
            yield f"our h {param} = {body}\nour user() = h ({client})", expected
            if body.startswith("q expose"):
                deferred = body.replace("expose", "f")
                for args, call in [
                    (f"{param} f", f"({client}) expose"),
                    (f"f {param}", f"expose ({client})"),
                ]:
                    yield f"our h {args} = {deferred}\nour user() = h {call}", expected
        for (q, _), wrap in product(GRANTS, WRAPPERS[1:5]):
            defs = f"our wrap {q} = {wrap}\nour h {param} = expose (q read)"
            yield defs + "\n" + r"our user() = h (wrap (\x -> \i -> x i))", 3040


def required(prelude, expected):
    # Each observed outer digit is a lower bound on the published row.
    # The language need not distinguish a single request from a sequence.
    if prelude == SHALLOW:
        return {"ask"} if expected in (7, 14, 37) else set()
    if expected > 3040:
        expected -= 3040  # A second, locally supplied read.
    ask, log = divmod(expected, 100)
    return {key for key, outside in [("ask", ask == 7), ("log", log == 8)] if outside}


def check(yulang, directory, replay):
    files = []
    wider = 0
    for prelude, run, cases in [
        (SHALLOW, "outer user()", single()),
        (TWO, "run(7,8,user())", paired()),
    ]:
        for body, expected in cases:
            text = f"{prelude}{body}\nsay ({run})\n"
            path = directory / f"case{len(files)}.yu"
            path.write_text(text, encoding="utf-8")
            files.append(path)
            result = subprocess.run(
                [yulang, "run", path], text=True, capture_output=True, timeout=10
            )
            if result.returncode or result.stdout != f"{expected}\n":
                raise SystemExit(f"{text}expected {expected}, got {result.stdout!r} {result.stderr}")
            scheme = subprocess.run(
                [yulang, "check", "--types", path], text=True, capture_output=True, timeout=10
            )
            match = re.search(r"^user: \(\) -> (?:\[([a-z, ]+)\] )?int$", scheme.stdout, re.M)
            if scheme.returncode or not match:
                raise SystemExit(f"{text}missing scheme: {scheme.stdout} {scheme.stderr}")
            actual = set(match[1].split(", ")) if match[1] else set()
            needed = required(prelude, expected)
            if not needed <= actual:
                raise SystemExit(f"{text}{match[0]} misses {needed - actual}")
            wider += actual != needed
    print(f"PASS {len(files)} calls and row bounds ({wider} wider than observed)", flush=True)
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
