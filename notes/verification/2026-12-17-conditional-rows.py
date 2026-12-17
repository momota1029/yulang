#!/usr/bin/env python3
"""Generate Yulang examples and check each final arrow and its execution.

    python3 notes/verification/2026-12-17-conditional-rows.py target/debug/yulang --lean

120 sources test 1,900 uses, and 24 more test 912 choices between formal
receivers. Pass --out to retain the sources and the per-declaration report.

The oracle evaluates a small vocabulary of handlers independently. It checks
the concrete checkN functions. It does not claim that every polymorphic type,
or every intermediate effect row printed for a generic helper, is principal.
"""

import argparse
import csv
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import chain, product
from pathlib import Path


HEADER = """act ask:
    our get: () -> int
act log:
    our get: () -> int
my outer(x: [_] _) = catch x:
    ask::get(), k -> outer (k 7)
    log::get(), k -> outer (k 8)
    v -> v
my source x = ask::get() * 100 + log::get()
my inner(x:[ask,log] _) = catch x:
    ask::get(), k -> inner (k 1)
    log::get(), k -> inner (k 2)
    v -> v
my ca(x:[ask] _) = catch x:
    ask::get(), k -> ca (k 3)
    v -> v
my cb(x:[log] _) = catch x:
    log::get(), k -> cb (k 4)
    v -> v
my skip(x:[_] _) = 9
my id x = x
my own x = x + ask::get()
my solo(x:[_] _) = log::get()
"""

# n protects both parents, a and l expose one, w exposes all.
MASKS = {"n": "", "a": "ask", "l": "log", "w": "_"}
CATCH = {"inner": {"ask": 1, "log": 2}, "ca": {"ask": 3}, "cb": {"log": 4}}
OUTER = {"ask": 7, "log": 8, "post": 6}
PAIRS = [
    ("inner", "id"), ("ca", "cb"), ("cb", "ca"), ("inner", "ca"),
    ("inner", "cb"), ("inner", "skip"), ("skip", "inner"), ("inner", "solo"),
    ("ca", "solo"), ("cb", "solo"), ("inner", "own"), ("own", "inner"),
    ("cb", "own"), ("ca", "own"), ("id", "solo"), ("solo", "ca"),
    ("id", "own"), ("skip", "own"), ("id", "id"),
]


def arg(name, mask):
    return f"({name}: _ -> [{MASKS[mask]}] _)" if mask != "n" else name


def observe(masks, consumers, source="source"):
    """Evaluate f(g(...)) inside out. Keep uncaught terms until the outer run.

    A term carries its coefficient, operation and permission at its origin.
    In particular, ignoring the argument erases its terms even if protected.
    The distinct ask::post operation cannot be caught by an ask::get arm.
    """
    assert len(masks) == len(consumers) + 1
    value = 0
    mask = masks[-1]
    if source == "post":
        terms = [(1, "post", mask)]
    else:
        terms = [(100, "ask", mask), (1, "log", mask)]
    for i in reversed(range(len(consumers))):
        f = consumers[i]
        if f == "skip":
            value, terms = 9, []
        elif f == "solo":
            value, terms = 0, [(1, "log", masks[i])]
        elif f == "own":
            terms.append((1, "ask", masks[i]))
        elif f != "id":
            keep = []
            for coefficient, op, mask in terms:
                if op in CATCH[f] and MASKS[mask] in ("_", op):
                    value += coefficient * CATCH[f][op]
                else:
                    keep.append((coefficient, op, mask))
            terms = keep

    row = set()
    for coefficient, op, _ in terms:
        row.add("ask" if op == "post" else op)
        value += coefficient * OUTER[op]
    return row, value


def alternative(on, left, right):
    # Type both branches but execute only the selected one.
    return left[0] | right[0], (left if on else right)[1]


def examples():
    comp = "our comp f (g: _ -> [_] _) x = f (g x)\n"
    for name in ("chain", "nested", "partial", "repeat"):
        for g, h in product(MASKS, repeat=2):
            filename = f"{name}_{g}{h}"
            inputs = f"{arg('g', g)} {arg('h', h)}"
            if name == "repeat":
                defs = f"our repeated {arg('f', g)} {arg('h', h)} x = f (f (h x))"
                calls = [
                    (f"repeated {a} source 1", observe(g + g + h, [a, a]))
                    for a in ("inner", "ca", "cb", "skip", "id", "solo", "own")
                ]
            else:
                if name == "chain":
                    defs = f"our chain f {inputs} x = f (g (h x))"
                    fn = "chain"
                else:
                    x = "" if name == "partial" else " x"
                    defs = comp + f"our nested f {inputs}{x} = comp f (comp g h){x}"
                    fn = "nested"
                calls = [
                    (f"{fn} {a} {b} source 1", observe("n" + g + h, [a, b]))
                    for a, b in PAIRS
                ]
            yield filename, HEADER, defs, calls

    for h in MASKS:
        base = f"our pair f g {arg('h', h)} x = "
        for name, body, left, right in [
            ("split", "f (h x) * 1000 + g (h x)", "f", "g"),
            ("repeat", "f (g (h x)) * 1000 + f (h x)", "fg", "f"),
            ("direct", "f (g (h x)) * 1000 + h x", "fg", ""),
            ("shared", "f (g (h x)) * 1000 + g (h x)", "fg", "g"),
        ]:
            calls = []
            for a, b in PAIRS:
                env = {"f": a, "g": b}
                r1, v1 = observe("n" * len(left) + h, [env[k] for k in left])
                r2, v2 = observe("n" * len(right) + h, [env[k] for k in right])
                calls.append((f"pair {a} {b} source 1", (r1 | r2, 1000 * v1 + v2)))
            yield f"shared_{name}_{h}", HEADER, base + body, calls

    for h in MASKS:
        part = "my later (a:[_] _) f = f a\n" + f"our comp f {arg('h', h)} x = f (h x)\n"
        defs = part + "our wait (h: _ -> [_] _) x = comp later h x"
        calls = [
            (f"wait source 1 {a}", observe("n" + h, [a]))
            for a in ("ca", "cb", "inner", "own", "id", "skip", "solo")
        ]
        yield "wait_" + h, HEADER, defs, calls
        calls = [
            (f"wait source 1 {a} {b}", observe("nn" + h, [a, b]))
            for a, b in PAIRS
        ]
        part += "my thenboth (a:[_] _) f g = f (g a)\n"
        for name, x in [("deferred", " x"), ("postponed", "")]:
            defs = part + f"our wait (h: _ -> [_] _){x} = comp thenboth h{x}"
            yield f"{name}_{h}", HEADER, defs, calls

    for h in MASKS:
        for tag in ("first", "second", "named", "group"):
            defs = f"our comp f g {arg('h', h)} x = f (g (h x))\n"
            named = tag in ("named", "group")
            if named:
                defs += "our selectflag b f g = if b: f else: g"

            def path(choice):
                return [choice, "id"] if tag in ("first", "named") else ["inner", choice]

            calls = []
            for a, b in [
                ("ca", "cb"), ("ca", "inner"), ("skip", "inner"), ("solo", "skip"),
                ("solo", "id"), ("own", "id"), ("ca", "id"),
            ]:
                left = observe("nn" + h, path(a))
                right = observe("nn" + h, path(b))
                for flag in ("true", "false"):
                    if named:
                        pick = f"(selectflag {flag} {a} {b})"
                    else:
                        pick = f"(if {flag}: {a} else: {b})"
                    body = f"comp {' '.join(path(pick))} source 1"
                    calls.append((body, alternative(flag == "true", left, right)))
            yield f"either_{tag}_{h}", HEADER, defs, calls

    sibling = HEADER.replace("act log:", "    our post: () -> int\nact log:").replace(
        "    log::get(), k -> outer", "    ask::post(), k -> outer (k 6)\n    log::get(), k -> outer"
    ) + "my post x = ask::post()\n"
    for h in MASKS:
        # Ordinary apply evaluates its strict x even if f ignores it.
        defs = f"our via f {arg('g', h)} x = apply f (g x)\nmy apply f x = f x"
        calls = [
            (f"via {f} source 1", ({"ask", "log"}, value))
            for f, value in [
                ("skip", 9), ("own", 715), ("id", 708), ("ca", 708),
                ("cb", 708), ("inner", 708), ("solo", 8),
            ]
        ]
        yield "strict_" + h, HEADER, defs, calls
        if h != "n":
            defs = f"our comp f g (x:[{MASKS[h]}] _) = f (g x)"
            calls = [
                (f"comp {a} {b} (source 1)", observe("nn" + h, [a, b]))
                for a, b in PAIRS
            ]
            yield "arguments_" + h, HEADER, defs, calls
        defs = f"our comp f g {arg('h', h)} x = f (g (h x))"
        calls = [
            (f"comp {a} {b} post 1", observe("nn" + h, [a, b], "post"))
            for a, b in PAIRS
        ]
        yield "sibling_" + h, sibling, defs, calls

    defs = comp + "my relay f (g: _ -> [_] _) x = comp f g x"
    calls = [
        (f"relay {f} source 1", observe("nw", [f]))
        for f in ("ca", "cb", "inner", "skip", "solo", "own", "id")
    ]
    yield "regeneralized", HEADER, defs, calls


def branches():
    """Select between *formal* consumers before or after applying h."""
    for h in MASKS:
        for shape, body in [
            ("choose", "(if b: f else: g) (h x)"),
            ("branch", "if b: f (h x) else: g (h x)"),
            ("pass", "(pick b f g) (h x)"),
            ("passeta", "pick b f g (h x)"),
            ("reuse", "(if b: same f else: same g) (h x)"),
            ("yes", "if b: f (g (h x)) else: g (f (h x))"),
        ]:
            defs = ""
            if shape.startswith("pass"):
                defs += "my pick b f g = if b: f else: g\n"
            if shape == "reuse":
                defs += "my same f = f\n"
            defs += f"our run b f g {arg('h', h)} x = {body}"
            calls = []
            for a, b in PAIRS:
                if shape == "yes":
                    left = observe("nn" + h, [a, b])
                    right = observe("nn" + h, [b, a])
                else:
                    left = observe("n" + h, [a])
                    right = observe("n" + h, [b])
                for flag in ("true", "false"):
                    call = f"run {flag} {a} {b} source 0"
                    calls.append((call, alternative(flag == "true", left, right)))
            yield f"conditional_{shape}{h}", HEADER, defs, calls


def invoke(cmd, timeout):
    result = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f"{' '.join(cmd)}\n{result.stderr or result.stdout}")
    return result.stdout.splitlines()


def compare(args, path, expected):
    declarations = invoke([args.yulang, "check", "--types-full", str(path)], args.timeout)
    values = invoke([args.yulang, "run", str(path)], args.timeout)
    public = {}
    for line in declarations:
        name, _, ty = line.partition(": ")
        if name.startswith("check"):
            if not ty:
                raise RuntimeError(f"{path}: missing type for {name}")
            if name in public:
                raise RuntimeError(f"{path}: duplicate declaration {name}")
            public[name] = ty
    if public.keys() != expected.keys() or len(values) != len(expected):
        raise RuntimeError(f"{path}: got {len(public)} checks and {len(values)} results, "
                           f"expected {len(expected)} of each")
    return [(public[fn], value) for fn, value in zip(expected, values)]


def check(args, directory):
    sources = chain(examples(), branches())
    paths = []
    files = calls = errors = 0
    mismatches = Counter()
    manifest = directory / "manifest.tsv"
    with manifest.open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, delimiter="\t")
        writer.writerow(["file", "function", "expected type", "expected value", "observed type", "observed value"])
        for name, header, defs, uses in sources:
            path = directory / f"{name}.yu"
            paths.append(path)
            files += 1
            calls += len(uses)
            expected = {}
            src = header + defs + "\n"
            for i, (expression, (row, value)) in enumerate(uses):
                fn = f"check{i}"
                effects = f"[{', '.join(sorted(row))}] " if row else ""
                expected[fn] = ("() -> " + effects + "int", str(value))
                src += f"our {fn}() = {expression}\n"
            src += "".join(f"say (outer ({fn}()))\n" for fn in expected)
            path.write_text(src, encoding="utf-8")
            try:
                observed = compare(args, path, expected)
            except (RuntimeError, subprocess.TimeoutExpired) as exc:
                print(exc, file=sys.stderr)
                errors += 1
                observed = [("", "")] * len(expected)
            for (fn, want), got in zip(expected.items(), observed):
                writer.writerow([path.name, fn, *want, *got])
                if not got[0]:
                    continue
                if got[0] != want[0]:
                    mismatches["type"] += 1
                if got[1] != want[1]:
                    mismatches["value"] += 1
                if want != got and sum(mismatches.values()) <= 8:
                    print(f"{path.name} {fn}: expected {want}, observed {got}", file=sys.stderr)
    print(f"{files} files, {calls} calls, manifest {manifest}")
    print(f"{errors} CLI errors, {mismatches['type']} type differences, "
          f"{mismatches['value']} value differences")
    if (files, calls) != (144, 2812) or len(set(paths)) != files:
        raise RuntimeError("unexpected size of the conditional row corpus")
    if errors or sum(mismatches.values()):
        return 1
    if args.lean:
        root = Path(__file__).resolve().parents[2]
        # The CLI check and manifest always include every case. Split only
        # the expensive kernel reduction over the two CI jobs.
        if args.lean != "all":
            paths = paths[int(args.lean == "odd")::2]
        subprocess.run([root / "lean/check-visibility.sh", *paths], check=True)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("yulang", type=Path)
    parser.add_argument("--lean", nargs="?", choices=["all", "even", "odd"], const="all",
                        help="also replay all sources in Lean, or one zero-based parity for CI")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--timeout", type=float, default=30, help="seconds per invocation")
    args = parser.parse_args()
    args.yulang = args.yulang.resolve()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        return check(args, args.out.resolve())
    with tempfile.TemporaryDirectory() as folder:
        return check(args, Path(folder))


if __name__ == "__main__":
    sys.exit(main())
