"""Run from a checkout. First argument is a comparison folder or a saved CSV."""
from decimal import Decimal
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '2026-12-31-recursive-code'))
import measure as previous


def programs(root, suite):
    folder = root / suite
    cases = sorted(folder.glob("*.out"))
    assert len(cases) == 15
    return folder, [(p.stem, Decimal(p.read_text().strip())) for p in cases]


if __name__ == '__main__':
    root = Path(sys.argv[1]).resolve()
    if root.is_dir():
        previous.cases = programs
        previous.measure(root, 'bench')
    else:
        previous.report(root)
