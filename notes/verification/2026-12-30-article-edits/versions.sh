# Reconstruct the source pair before the concurrent type and paper changes.
set -euo pipefail
bash "$(dirname "$0")/../2026-12-30-everyday-release/versions.sh" "$1"
root=$(realpath "$1")
cp -a "$root/after" "$root/print"
git diff --binary 1ff73f135b^ 1ff73f135b -- crates/yu-core/src | git -C "$root/print" apply
