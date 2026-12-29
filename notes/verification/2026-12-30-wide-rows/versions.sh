# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-integer-subproblems/versions.sh" "${1:?new directory}")
cp -a "$w/layer" "$w/wider"
git diff --binary e69b6a7eca^ e69b6a7eca -- crates/yu-core/src | git -C "$w/wider" apply --no-index
printf '%s\n' "$w"
