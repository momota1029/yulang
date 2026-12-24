"""Rewrite a linked file around an unchanged caller, including empty candidate sets."""
from collections import Counter
from pathlib import Path
import sys
import tempfile

import ordered

ENTRY = """use mod parts::*
report [1,3]
report [4,1]
"""
PART = r"""mod nested:
    my give k = k 7
    our pick xs = if any xs > 2: 1 else: 0
    our visit x =
        if x == 1: loop::next()
        say x
    our call() = {my y = [give(do)]; say y; y*2}
pub report xs =
    my next xs = xs
    my select xs = next xs
    say: nested::pick (select xs)
    loop::for_in xs nested::visit
    say: nested::call()
"""
PLAIN = PART.replace("loop::next()", "say 91").replace(
    "loop::for_in xs nested::visit", "nested::visit xs[0]"
).replace("any xs", "xs[1]").replace(
    "give(do)]; say y; y*2", r"give(\q -> q+1)]; say y[0]; y[0]*2"
)


def variants():
    # "any" and "all" are the same size but need different results.
    cases = [("xs[1]", 1, 0), ("any xs", 1, 1), ("all xs", 0, 0)]
    for query, a, b in cases:
        yield PLAIN.replace("xs[1]", query), f"{a}\n91\n1\n8\n16\n{b}\n4\n8\n16\n"
    for query, a, b in reversed(cases):
        yield PART.replace("any xs", query), f"{a}\n3\n7\n[14]\n{b}\n4\n7\n[14]\n"
    yield PLAIN, "1\n91\n1\n8\n16\n0\n4\n8\n16\n"


def stamp(home):
    image, = (home / "yulang/checked").glob("*.yuc")
    info = image.stat()
    return image.name, info.st_ino, info.st_mtime_ns, info.st_size


def compare(folder, binaries):
    entry = folder / "main.yu"
    entry.write_text(ENTRY)
    homes = [folder / f"cache{i}" for i in range(len(binaries))]
    for home in homes:
        home.mkdir(mode=0o700)
    stamps = {}
    results = Counter()
    for part, want in variants():
        (folder / "parts.yu").write_text(part)
        for depth in (None, "0", "1", "2", "3", "4", "5", "6", "7", "8", "128"):
            reference = ordered.run(binaries[0], entry, depth)
            status, out, err = reference
            results[status] += 1
            if status not in (0, 1) or (depth in (None, "128") and status):
                raise ValueError((part, depth, status, err[:400]))
            if not status and (out != want.encode() or err):
                raise ValueError((part, depth, out, want, err[:400]))
            for i, (binary, home) in enumerate(zip(binaries, homes, strict=True)):
                if i and ordered.run(binary, entry, depth) != reference:
                    raise ValueError((part, binary, depth, "disabled"))
                if ordered.run(binary, entry, depth, home=home) != reference:
                    raise ValueError((part, binary, depth, "enabled"))
                saved = stamp(home)
                # The default run immediately follows an edit. Changing
                # only the depth should leave that checked image untouched.
                replaced = saved != stamps.get(home)
                if replaced != (depth is None):
                    raise ValueError((part, binary, depth, "unexpected reuse or replacement"))
                stamps[home] = saved
    print("depths and edits", dict(results), len(binaries), "builds")


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("usage: candidates.py OLD_YULANG NEW_YULANG [OTHER_BUILD ...]")
    with tempfile.TemporaryDirectory() as work:
        compare(Path(work), sys.argv[1:])
