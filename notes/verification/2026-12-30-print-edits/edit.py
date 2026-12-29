"""The existing paired probe with reuse on edits enabled."""
from pathlib import Path
from runpy import run_path
import sys

if __name__ == "__main__":
    base = Path(__file__).resolve().parents[1] / "2026-12-30-print-images/edit.py"
    run_path(str(base))["main"](Path(sys.argv[1]).resolve(),
                                Path(sys.argv[2]).resolve(strict=True),
                                int(sys.argv[3]), reuse_edit=True)
