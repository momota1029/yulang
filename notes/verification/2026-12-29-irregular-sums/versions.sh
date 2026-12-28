# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-selected-sums/versions.sh" "${1:?new directory}")
cp -a "$w/fused" "$w/choice"
git diff --binary 36f5e4faf7^ 36f5e4faf7 -- crates/yu-core/src | git -C "$w/choice" apply --no-index
printf '%s\n' "$w"
