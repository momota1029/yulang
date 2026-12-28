"""Check the original short fixed-point range with the same harness."""
from pathlib import Path
import sys

from curves import measure, report

if len(sys.argv) == 2:
    report(Path(sys.argv[1]), ("short",))
else:
    path = Path(__file__).resolve().with_name("short.yu")
    measure(Path(sys.argv[1]), None, sys.argv[2], ("short",), str(path))
