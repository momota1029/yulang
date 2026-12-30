set -euo pipefail
bash "$(dirname "$0")/../2026-12-30-article-edits/versions.sh" "$1"
root=$(realpath "$1")
cp -a "$root/print" "$root/link"
git diff --binary 985be2cd45^ 985be2cd45 -- crates/yu-core/src | git -C "$root/link" apply
