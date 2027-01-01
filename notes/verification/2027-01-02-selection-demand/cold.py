"""Limit a disposable copy of cli.py to the ambiguous first-save comparison."""
from pathlib import Path
import sys

path = Path(sys.argv[1])
text = path.read_text()
for old, new in [
    ('for case in ("math", "paper"):', 'for case in ("math",):'),
    ('for mode in (["same"] if restart else ["cold", "same", "edit"]):', 'for mode in ["cold"]:'),
]:
    assert text.count(old) == 1
    text = text.replace(old, new)
path.write_text(text)
