"""Wire the experiment into a disposable, clean checkout only."""
import argparse
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
parser.add_argument("--shared-index", action="store_true")
args = parser.parse_args()
root = args.checkout.resolve()
tree = Path(__file__).resolve().parent / "tree"
if tree.is_relative_to(root) or not (root / ".git").is_file():
    raise SystemExit("use a separate disposable git worktree")
if subprocess.check_output(["git", "status", "--porcelain"], cwd=root):
    raise SystemExit("the disposable worktree must start clean")
if subprocess.check_output(["git", "branch", "--show-current"], cwd=root).strip():
    raise SystemExit("use a detached worktree")

dep = f'package = "yu-index-tree", path = {json.dumps(str(tree))}'
if args.shared_index:
    dep += ', features = ["shared-index"]'
for crate, old, new in [
    ("yu-syntax", 'rowan = "0.15"', 'rowan = { ' + dep + ' }'),
    ("yu-core", 'rowan = { version = "0.15",', 'rowan = { ' + dep + ','),
]:
    manifest = root / "crates" / crate / "Cargo.toml"
    source = manifest.read_text()
    assert source.count(old) == 1
    manifest.write_text(source.replace(old, new))
