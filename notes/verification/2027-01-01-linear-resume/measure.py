"""Use the common paired timing harness with the new 14 inputs."""
from decimal import Decimal
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

file = Path(__file__).resolve().parents[1] / "2026-12-31-recursive-code/measure.py"
spec = spec_from_file_location("paired", file)
paired = module_from_spec(spec)
spec.loader.exec_module(paired)
existing = paired.cases


def cases(root, suite):
    if suite == "daily":
        return existing(root, suite)
    assert suite == "linear"
    folder = root / "cases"
    data = [(p.stem, Decimal(p.read_text().strip())) for p in sorted(folder.glob("*.out"))]
    assert len(data) == 14
    return folder, data


paired.cases = cases
path = Path(sys.argv[1]).resolve()
if path.is_dir():
    paired.measure(path, sys.argv[2])
else:
    paired.report(path)
