# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-reversed-runs/versions.sh" "${1:?new directory}")
cp -a "$w/turned" "$w/quantile"
git diff --binary 79e3f50081^ 79e3f50081 -- lib/std/stats/order.yu | git -C "$w/quantile" apply --no-index
printf '%s\n' "$w"
