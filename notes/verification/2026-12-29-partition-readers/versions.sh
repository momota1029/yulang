# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-quantile-positions/versions.sh" "${1:?new directory}")
cp -a "$w/picks" "$w/common"
git diff --binary 8d8109bca1^ 8d8109bca1 -- lib/std/stats/order.yu | git -C "$w/common" apply --no-index
printf '%s\n' "$w"
