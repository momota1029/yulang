"""Alternate two builds of the register VM over the 16 inputs."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "2026-12-30-map-and-text"))
import paired

paired.engines = ("base", "jit")
d = Path(sys.argv[1]).resolve()
if d.is_dir():
    paired.measure(d, 16)
else:
    paired.report(d, 16)
