"""Alternate two builds of the register VM over construction or read inputs."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-30-map-and-text"))
import paired

paired.engines = ("base", "jit")
d = Path(sys.argv[1]).resolve()
count = 2 if "--read" in sys.argv else 12
if d.is_dir():
    paired.measure(d, count)
else:
    paired.report(d, count)
