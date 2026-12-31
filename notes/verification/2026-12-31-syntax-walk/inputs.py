"""Nested declaration/capture families and diagnostic order checks."""
from pathlib import Path
import sys


def families(n):
    def local(body, use):
        for i in reversed(range(n)):
            body = f"{{ my f{i} x = {body}; {use(i)} }}"
        return f"my outer x = {body}\nsay: outer 1\n"

    yield "closed", local("0", lambda _: "0")
    yield "param", local("x", lambda _: "x")
    yield "global", "my a = 7\n" + local("a", lambda _: "a")
    yield "capture", "my a = 7\n" + local("x+a", lambda _: "x+a")
    yield "lambda", "my outer x = " + "(\\x -> " * n + "x" + ")" * n + "\n"
    ty = "list (" * n + "int" + ")" * n
    yield "nested", f"my keep (x:{ty}) = x\n"
    yield "deep", f"my keep x = (x as {ty})\n"
    yield "wide", "".join(f"my f{i} (x:int) = (x as int)\n" for i in range(n))


def checks():
    for i, term in enumerate([
        "x", "y", "missing", "q::missing", "if true: y else: f y", "(x, y, x)", "y as int", "y as missing",
        "{key:x,other:y,}", "{my x = y; x}", "case y: z -> (x,z)",
        "(\\x -> y+x) x", "(\\y -> x+y) y", "g x", "if true: x else: missing",
    ]):
        for j, head in enumerate(["f y", "f (y:int)", "f {y = x}", "f x"]):
            yield f"shadow_{i:02}_{j}", f"my outer x =\n    my {head} = {term}\n    f x\nsay: outer 2\n"
    for i, prefix in enumerate(["", "mod m:\n    "]):
        for j, bad in enumerate(["0", "false", "[x]", "(0:int)"]):
            indent = "    " if prefix else ""
            for k, first in enumerate(["bad::t", "int", "std::missing::t"]):
                yield f"order_{i}_{j}_{k}", f"{prefix}my f (x:{first}) {bad} = x\n{indent}my g (z:bad::t) = z\n"
    for i, default in enumerate(["x", "a+x", "b", "missing", "(\\z -> x+z) a"]):
        yield f"default_{i}", f"my outer x =\n    my f y =\n        my g {{a = 2, b = {default}}} = a+b+y\n        g {{a:1,}}\n    f x\nsay: outer 1\n"


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    (directory / "depth").mkdir()
    (directory / "probes").mkdir()
    for n in [1, 2, 4, 8, 12, 16, 20, 32, 64]:
        for label, source in families(n):
            (directory / "depth" / f"{label}_{n:02}.yu").write_text(source)
    for label, source in checks():
        (directory / "probes" / f"{label}.yu").write_text(source)
