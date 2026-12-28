# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-indexed-gather/versions.sh" "${1:?new directory}")
cp -a "$w/joint" "$w/selected"
git diff --binary 967d29925c^ 967d29925c -- crates/yu-core/src | git -C "$w/selected" apply --no-index
printf '%s\n' "$w"
