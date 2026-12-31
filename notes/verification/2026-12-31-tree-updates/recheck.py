"""Repeat the unrelated changes with a reversal of every pair."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-call-windows"))
import alternate

alternate.names = ("knapsack", "bfs", "log", "life", "bst")
path = Path(sys.argv[1]).resolve()
alternate.measure(path) if path.is_dir() else alternate.summary(path)
