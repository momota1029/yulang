# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-two-runs/versions.sh" "${1:?new directory}")
cp -a "$w/tworuns" "$w/turned"
git diff --binary 9936409512^ 9936409512 -- lib/std/stats/order.yu | git -C "$w/turned" apply --no-index
printf '%s\n' "$w"
