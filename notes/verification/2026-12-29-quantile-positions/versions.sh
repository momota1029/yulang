# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-quantile-selection/versions.sh" "${1:?new directory}")
cp -a "$w/quantile" "$w/picks"
git diff --binary 0e49dcd03c^ 0e49dcd03c -- lib/std/stats/order.yu | git -C "$w/picks" apply --no-index
printf '%s\n' "$w"
