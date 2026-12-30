set -euo pipefail
bash "$(dirname "$0")/../2026-12-30-article-edits/versions.sh" "$1"
root=$(realpath "$1")
cp -a "$root/print" "$root/link"
git diff --binary 97e6d37162^ 97e6d37162 -- crates/yu-core/src | git -C "$root/link" apply
