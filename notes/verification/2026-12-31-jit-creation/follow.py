"""Repeat the one-call alternation in independent old/new process pairs."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-call-windows"))
import alternate

alternate.names = ('log', 'gcd', 'knapsack', 'bank')
if int(sys.argv[2]) == 1:
    alternate.names = alternate.names[::-1]
target = Path(sys.argv[1]).resolve()
alternate.measure(target) if target.is_dir() else alternate.summary(target)
