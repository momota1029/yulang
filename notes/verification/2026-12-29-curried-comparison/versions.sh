# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-avl-updates/versions.sh" "${1:?new directory}")
cp -a "$w/cached" "$w/pair"
git diff --binary 5f1ef2f4f6^ 5f1ef2f4f6 -- crates/yu-core/src | git -C "$w/pair" apply --no-index
printf '%s\n' "$w"
