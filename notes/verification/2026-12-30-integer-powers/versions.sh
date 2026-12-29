# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-reuse-integers/versions.sh" "${1:?new directory}")
cp -a "$w/reuse135" "$w/power"
git diff --binary d3b1c752fe^ d3b1c752fe -- crates/yu-core/src | git -C "$w/power" apply --no-index
printf '%s\n' "$w"
