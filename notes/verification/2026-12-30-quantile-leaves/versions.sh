# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-partition-readers/versions.sh" "${1:?new directory}")
cp -a "$w/common" "$w/small"
git diff --binary dda459f6ec^ dda459f6ec -- lib/std/stats/order.yu | git -C "$w/small" apply --no-index
printf '%s\n' "$w"
