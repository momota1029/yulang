# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-repeated-index/versions.sh" "${1:?new directory}")
cp -a "$w/shared" "$w/down"
git diff --binary 17de9cdcc6^ 17de9cdcc6 -- lib/std/stats/order.yu | git -C "$w/down" apply --no-index
printf '%s\n' "$w"
