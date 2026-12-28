"""Use the VM layout experiment's counterbalanced order and byte checks."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-28-vm-operands"))
import layouts

VERSIONS = ("before", "packed", "native", "lazy")

if __name__ == "__main__":
    if len(sys.argv) == 2:
        import results
        results.layouts(Path(sys.argv[1]), VERSIONS)
        sys.exit(0)
    workers, font, mode, start = sys.argv[1:]
    for task in (layouts.TASKS if int(start) == 0 else layouts.TASKS[::-1]):
        layouts.run(Path(workers), task, font, mode, int(start), VERSIONS)
