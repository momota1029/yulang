"""Alternate the same release drivers as the original recursive JIT comparison."""
from decimal import Decimal
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "2026-12-31-recursive-code"))
import measure as previous


def view_cases(root, suite):
    assert suite == 'view'
    folder = root / 'compare'
    files = sorted(folder.glob('view-*.out'))
    assert len(files) == 8
    return folder, [(p.stem, Decimal(p.read_text().strip())) for p in files]


if __name__ == '__main__':
    root = Path(sys.argv[1]).resolve()
    if root.is_dir():
        suite = sys.argv[2]
        if suite == 'view':
            previous.cases = view_cases
        previous.measure(root, suite)
    else:
        previous.report(root)
