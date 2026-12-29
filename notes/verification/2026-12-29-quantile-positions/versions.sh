# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-quantile-selection/versions.sh" "${1:?new directory}")
cp -a "$w/quantile" "$w/picks"
git diff --binary dfdf7d5899^ dfdf7d5899 -- lib/std/stats/order.yu | git -C "$w/picks" apply --no-index
printf '%s\n' "$w"
