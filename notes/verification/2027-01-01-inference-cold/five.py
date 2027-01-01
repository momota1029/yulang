"""Run five pairs with the new worker driving the existing baseline."""
from pathlib import Path
import sys

probe = Path(sys.argv[1]) / "bench/probe.rs"
src = probe.read_text()
for old, new in [
    ("Run as the baseline, pinned to one CPU. The candidate", "Run as the candidate, pinned to one CPU. The baseline"),
    ("--pair AFTER", "--pair BEFORE"),
    ("fn pair(after: String", "fn pair(before: String"),
    ("Command::new(after)", "Command::new(before)"),
    ("candidate stopped", "baseline stopped"),
    ("for sample in 0..4 {", "for sample in 0..6 {"),
    # Preserve the side numbers, case order and alternation.
    ("if side == 0 {", "if side == 1 {"),
]:
    assert src.count(old) == 1, old
    src = src.replace(old, new)
probe.write_text(src)
