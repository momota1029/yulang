# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-repeated-index/versions.sh" "${1:?new directory}")
cp -a "$w/shared" "$w/down"
git diff --binary ae399b335c^ ae399b335c -- lib/std/stats/order.yu | git -C "$w/down" apply --no-index
printf '%s\n' "$w"
