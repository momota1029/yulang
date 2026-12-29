# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-partition-readers/versions.sh" "${1:?new directory}")
cp -a "$w/common" "$w/step"
git diff --binary 719545fb24^ 719545fb24 -- crates/yu-core/src | git -C "$w/step" apply --no-index
printf '%s\n' "$w"
