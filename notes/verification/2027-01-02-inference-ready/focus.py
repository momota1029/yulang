"""Chains and a cycle from rows/retry.rs, plus independent and lexical calls."""
from pathlib import Path
import sys

dst = Path(sys.argv[1])
for name, suffix in (("chain", "s.n"), ("bad", "1 2")):
    (dst / f"{name}.yu").write_text(
        "struct shift {n:int} with:\n" +
        "".join(f"    our s.m{i} = s.m{i+1}\n" for i in range(9)) +
        f"    our s.m9 = {suffix}\nsay: (shift {{n:41}}).m0\n")
(dst / "cycle.yu").write_text("""struct shift {n:int} with:
    our s.left k = if k == 0: s.n else: s.right (k-1)
    our s.right k = if k == 0: s.n+1 else: s.left (k-1)
my v = shift {n:7}
say (v.left 2,v.right 2)
""")
for name in ("wide", "deep"):
    def body(i):
        return "x + 1" if i == 0 or name == "wide" else f"f{i-1} (x + 1)"
    (dst / f"{name}.yu").write_text(
        "".join(f"our f{i} (x:int) = {body(i)}\n" for i in range(32)) + "say (f31 2)\n")
