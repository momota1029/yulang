"""Recheck the three slowest relative changes in the everyday suite."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-call-windows"))
import alternate

alternate.names = ('bank', 'bfs', 'concat', 'knapsack')
target = Path(sys.argv[1]).resolve()
alternate.measure(target) if target.is_dir() else alternate.summary(target)
