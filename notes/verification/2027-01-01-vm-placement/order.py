"""Reproduce the CLI's order for independent drivers. Check the training outputs."""
from pathlib import Path
import runpy
import sys

tool = Path(__file__).resolve().parents[3] / "scripts/release/build-ordered.py"
module = runpy.run_path(str(tool))
root = Path(sys.argv[1]).resolve()
inputs = root.parent / "inputs"
exe = root / "yuami"
table = module["symbols"](exe)
profiles = []
for case in ["cases/init", "paths/border"]:
    path = inputs / (case + ".yu")
    profiles.append(module["profile"](exe, table, path, root / (path.stem + ".ir")))
names = module["ordered"](table, profiles)
(root / "full.txt").write_text("".join(n + "\n" for n in names))
