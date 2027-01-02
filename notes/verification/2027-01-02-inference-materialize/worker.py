"""Extend the existing in-process check_at worker with alias and copy cases."""
from pathlib import Path
import subprocess
import sys

p = Path("notes/verification/2027-01-02-inference-lazy/worker.py")
s = subprocess.check_output([sys.executable, "-B", p], text=True)
a = s.index('    for name in ["read4"')
b = s.index(' {\n', a)
names = [f"{prefix}{width}" for width in (4, 32, 128)
         for prefix in ("read", "whole", "alias", "same", "copy")]
print(s[:a] + "    for name in " + str(names).replace("'", '"') + s[b:], end="")
