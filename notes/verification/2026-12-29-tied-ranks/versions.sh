# Only the changes to the library are applied on top of the fixed compiler.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-ascending-order/versions.sh" "${1:?new directory}")
cp -a "$w/ascending" "$w/solid"
git diff --binary 620321eb21^ 620321eb21 -- lib/std/stats/order.yu | git -C "$w/solid" apply --no-index
printf '%s\n' "$w"
