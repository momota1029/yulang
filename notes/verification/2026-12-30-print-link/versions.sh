# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-print-edits/versions.sh" "${1:?new directory}")
cp -a "$w/edits" "$w/linear"
git diff --binary 48d3f69ec6^ 48d3f69ec6 -- crates/yu-core/src | git -C "$w/linear" apply --no-index
printf '%s\n' "$w"
