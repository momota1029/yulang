"""Use the same balanced execution harness for two stdout-only curve programs."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-29-register-defaults"))
from repeat import measure
from steady import report

tasks = ("polyline", "angles")
if __name__ == "__main__":
    if len(sys.argv) == 3:
        measure(Path(sys.argv[1]), None, sys.argv[2], tasks,
                "notes/verification/2026-12-27-render/{}.yu")
    else:
        report(Path(sys.argv[1]), tasks)
