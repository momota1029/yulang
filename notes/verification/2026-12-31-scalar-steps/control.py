"""Vary the row columns, predicate, live edge, divisor, and accumulator update."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-31-first-traversal"))
import cold


def div(a, b):
    return (1 if a*b >= 0 else -1) * (abs(a) // abs(b))


def rem(a, b):
    return a - b * div(a, b)


updates = {
    "greater": ("if x > y: s+3*x-y else: s+x*y",
                lambda s,x,y: s+3*x-y if x > y else s+x*y),
    "threshold": ("if x < 5: s+y else: s-2*y",
                  lambda s,x,y: s+y if x < 5 else s-2*y),
    "equality": ("if x == 0: s+y else: s", lambda s,x,y: s+y if x == 0 else s),
    "negative": ("std::int::div (s-7*y+x) (-5)", lambda s,x,y: div(s-7*y+x,-5)),
    "quadratic": ("std::int::div (s+x*y) 7", lambda s,x,y: div(s+x*y,7)),
    "remainder": ("std::int::mod (s-x*x+y) (-37)", lambda s,x,y: rem(s-x*x+y,-37)),
    # These predicates and divisors must retain the checked row interpreter.
    "state_test": ("if x < s: s-y else: s+x", lambda s,x,y: s-y if x < s else s+x),
    "variable": ("std::int::div (s+y) (x+103)", lambda s,x,y: div(s+y,x+103)),
}
cold.cases = ["branch", "divide", *updates]


def prepare(root, work):
    folder = work / "cases"
    folder.mkdir()
    for k in cold.engines:
        (work / ("run-cold-" + k)).symlink_to(root / ("run-cold-" + k))
    for case in ("branch", "divide"):
        for suffix in (".yu", ".out"):
            name = case + suffix
            (folder / name).symlink_to(root / "cases" / name)
    prefix = r"""my xs = (0..<4096).map: \i -> (std::int::mod (2711-37*i) (-101),std::int::div (i-1100) 13)
"""
    for name, (body, update) in updates.items():
        src = prefix + f"my step s (x,y) = {body}\nsay: xs.fold (-33) step\n"
        s = -33
        for i in range(4096):
            s = update(s, rem(2711-37*i,-101), div(i-1100,13))
        (folder / (name + ".yu")).write_text(src)
        (folder / (name + ".out")).write_text(f"{s}\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    path = Path(sys.argv[1]).resolve()
    if path.is_dir():
        with TemporaryDirectory(dir=path) as tmp:
            prepare(path, Path(tmp))
            cold.measure(Path(tmp))
    else:
        cold.report(path)
