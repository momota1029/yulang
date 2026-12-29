# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-descending-order/versions.sh" "${1:?new directory}")
cp -a "$w/down" "$w/tworuns"
git diff --binary 607a455ad6^ 607a455ad6 -- lib/std/stats/order.yu | git -C "$w/tworuns" apply --no-index
printf '%s\n' "$w"
