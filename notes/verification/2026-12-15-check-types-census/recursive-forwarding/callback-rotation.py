"""Capture checked public types and exact output for recursive callbacks."""
import argparse, json, re, subprocess
from pathlib import Path
ask=r"""act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
"""
programs={
"callback-passthrough": (r"""our go(n: int, f) = if n == 0: f() else: go(n - 1, f)
say: go(3, \() -> 7)
""", "7\n"),
"integer-permutation": (r"""our go(n: int, x: int, y: int) = if n == 0: x * 10 + y else: go(n - 1, y, x)
say: go(2, 1, 2)
""", "12\n"),
"local-callback": (r"""our go(n: int, f) = if n == 0: f() else:
    my g() = f()
    go(n - 1, g)
say: go(3, \() -> 7)
""", "7\n"),
"annotated-callback": (r"""our go(n: int, f: () -> int): int = if n == 0: f() else: go(n - 1, \() -> f())
say: go(3, \() -> 7)
""", "7\n"),
"callback-permutation": (r"""our go(n: int, f, g) = if n == 0: f() * 10 + g() else: go(n - 1, g, f)
say: go(0, \() -> 1, \() -> 2)
say: go(1, \() -> 1, \() -> 2)
say: go(2, \() -> 1, \() -> 2)
say: go(3, \() -> 1, \() -> 2)
""", "12\n21\n12\n21\n"),
"layered-callback": (ask+r"""our go(n: int, f) = if n == 0: f() else:
    my g() = f() * 10 + ask::get()
    run(n, go(n - 1, g))
say: run(9, go(3, \() -> ask::get()))
""","9321\n"),
"protected-permutation": (ask+r"""our go(n: int, f: () -> [ask] _, g) =
    if n == 0: f() * 10 + g() else: run(n, go(n - 1, g, f))
our z() = ask::get()
say: run(9, go(0, z, z))
say: run(9, go(1, z, z))
say: run(9, go(2, z, z))
say: run(9, go(3, z, z))
say: run(9, go(4, z, z))
""","99\n91\n29\n93\n49\n"),
"recursion-from-callback": (ask+r"""our a(n: int, h) = run(n, h (\() -> ask::get()))
our loop(m: int): int = if m == 0: 0 else: a(m, \x -> loop(m - 1) * 10 + x())
say: loop 3
""","123\n"),
"bare-operation-argument": (ask+"""our app f = f ask::get
""",None),
"operation-as-initializer": (ask+"""our c = ask::get
""",None),
"mutable-callback": (r"""{
    my seven() = 7
    my $r = seven
    $r()
}.say
""","7\n"),
"mutable-effectful-callback": (ask+r"""our inner f = {
    my $r = f
    run(1, $r() * 10 + ask::get())
}
say: run(9, inner (\() -> ask::get()))
""","91\n"),
}
programs["typed-incrementing-wrapper"] = (
    r"""our go(n: int, f: () -> int): int =
    if n == 0: f() else: go(n - 1, \() -> f() + 1)
say: go(0, \() -> 10)
say: go(1, \() -> 10)
say: go(2, \() -> 10)
say: go(3, \() -> 10)
say: go(2, \() -> 30)
""", "10\n11\n12\n13\n32\n",
)
# Different returned hundreds distinguish which closure body ran, in
# addition to which handler supplied the last digits.
programs["distinct-protected-permutation"] = (ask + """our go(n: int, f: () -> [ask] _, g) =
    if n == 0: (f(), g()) else: run(n, go(n - 1, g, f))
our left() = 100 + ask::get()
our right() = 200 + ask::get()
say: run(9, go(0, left, right))
say: run(9, go(1, left, right))
say: run(9, go(2, left, right))
say: run(9, go(3, left, right))
say: run(9, go(4, left, right))
""",
    '(109, 209)\n(209, 101)\n(102, 209)\n(209, 103)\n(104, 209)\n')
programs["unrolled-distinct-protected-permutation"] = (ask + """our zero(f: () -> [ask] _, g) = (f(), g())
our one(f: () -> [ask] _, g) = run(1, zero(g, f))
our two(f: () -> [ask] _, g) = run(2, one(g, f))
our three(f: () -> [ask] _, g) = run(3, two(g, f))
our four(f: () -> [ask] _, g) = run(4, three(g, f))
our left() = 100 + ask::get()
our right() = 200 + ask::get()
say: run(9, zero(left, right))
say: run(9, one(left, right))
say: run(9, two(left, right))
say: run(9, three(left, right))
say: run(9, four(left, right))
""",
    '(109, 209)\n(209, 101)\n(102, 209)\n(209, 103)\n(104, 209)\n')

# Both explicitly typed and inferred direct calls use lexical closures.
typed, target = programs["callback-permutation"]
programs["typed-callback-permutation"] = (
    typed.replace("our go(n: int, f, g)", "our go(n: int, f: () -> int, g: () -> int): int"),
    target,
)
programs["pure-callback-permutation"] = (
    programs["typed-callback-permutation"][0].replace("() -> int", "() -> [] int"),
    target,
)
# Compare the same outer handler with an explicit call and with a new
# identity wrapper. The two outer return values distinguish which handler ran.
protected_unit = ask + r"""our z() = ask::get()
our go(n: int, f: () -> int): int = if n == 0: f() else:
"""
protected_roots = """say: run(9, go(0, z))
say: run(8, go(1, z))
say: run(9, go(3, z))
say: run(8, go(4, z))
"""
for shape, body in (
    ("direct", "    run(n, go(n - 1, f))\n"),
    ("lambda", "    run(n, go(n - 1, \\() -> f()))\n"),
    ("local", "    my g() = f()\n    run(n, go(n - 1, g))\n"),
):
    name = "hidden-unit-" + shape
    programs[name] = (protected_unit + body + protected_roots, "9\n8\n9\n8\n")
    programs[name + "-without-handler"] = (protected_unit + body + "go(2, z)\n", None)
# A body containing arithmetic cannot be collapsed to the captured f.
# Record the real rejection until this larger case is supported; when
# accepted it must yield 12, not 9.
programs["protected-incrementing-wrapper"] = (
    protected_unit + "    run(n, go(n - 1, \\() -> f() + 1))\nsay: run(9, go(3, z))\n",
    "12\n",
)

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("binary", type=Path)
p.add_argument("--emit-dir", type=Path)
p.add_argument("--capture-matrix", action="store_true",
               help="compare recursive scalar captures to their explicit recurrence")
p.add_argument("--assert-pass", choices=sorted(programs), action="append", default=[])
args = p.parse_args()
binary = args.binary.resolve()
if args.emit_dir:
    args.emit_dir.mkdir(parents=True, exist_ok=True)
for name, (source,wanted) in programs.items():
    if args.emit_dir:
        (args.emit_dir / (name + ".yu")).write_text(source)
    methods = {}
    for mode, opt in [("check", "--types-full"), ("run", "--print-roots")]:
        p = subprocess.run([str(binary), mode, opt, "-"], input=source, text=True,
                           capture_output=True, timeout=12)
        methods[mode] = dict(code=p.returncode, out=p.stdout, err=p.stderr)
    print(json.dumps(dict(name=name, target_stdout=wanted, **methods), ensure_ascii=False),
          flush=True)
    if name in args.assert_pass:
        assert all(r["code"] == 0 for r in methods.values()), (name, methods)
        actual, separator, roots = methods["run"]["out"].partition("run roots ")
        assert separator and actual == wanted, (name, wanted, actual)
        assert "…" not in methods["check"]["out"], (name, methods["check"])

if args.capture_matrix:
    samples = [(n, k, seed) for n in range(7) for k in [2, 11] for seed in [3, 17]]
    tests = 0
    for mode in ("tail", "left", "right"):
        for named in (False, True):
            for a, b, c in [(1, 1, 0), (2, 3, 1), (3, 2, 5), (0, 4, 2)]:
                wrapper = f"f()*{a}+n*{b}+k+{c}"
                new = "g" if named else f"\\() -> {wrapper}"
                call = f"go(n-1,k+3,{new})"
                if mode == "left":
                    call += "+(100*n)"
                elif mode == "right":
                    call = "(100*n)+" + call
                declaration = f"    my g() = {wrapper}\n" if named else ""
                source = (
                    "our go(n: int,k: int,f: () -> int): int = if n == 0: f() else:\n"
                    + declaration + "    " + call + "\n"
                    + "\n".join(f"go({n},{k},\\() -> {seed})" for n, k, seed in samples)
                )
                expected = []
                for n, k, seed in samples:
                    x = seed
                    for i in range(n):
                        # The newest callback calls the older one first.
                        x = a * x + (n - i) * b + k + 3 * i + c
                    expected.append(x if mode == "tail" else x + 100 * n * (n + 1) // 2)
                run = subprocess.run([str(binary), "run", "--print-roots", "-"],
                                     input=source, text=True, capture_output=True, timeout=12)
                case = (mode, named, a, b, c)
                assert run.returncode == 0, (case, run.stderr)
                output = re.search(r"^run roots (\[[0-9, ]*\])$", run.stdout, re.M)
                assert output and json.loads(output[1]) == expected, (case, run.stdout, expected)
                tests += len(expected)
    print(json.dumps({"name": "capture-matrix", "roots_checked": tests}), flush=True)
