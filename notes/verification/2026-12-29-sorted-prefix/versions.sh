# Only the changes to the library are applied on top of the fixed compiler.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-ascending-order/versions.sh" "${1:?new directory}")
cp -a "$w/ascending" "$w/prefix"
git diff --binary 0741afad05^ 0741afad05 -- lib/std/stats/order.yu | git -C "$w/prefix" apply --no-index
printf '%s\n' "$w"
