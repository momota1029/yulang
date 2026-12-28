# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-selected-indices/versions.sh" "${1:?new directory}")
cp -a "$w/selected" "$w/fused"
git diff --binary 1fdb679054^ 1fdb679054 -- crates/yu-core/src | git -C "$w/fused" apply --no-index
printf '%s\n' "$w"
