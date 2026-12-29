# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-packed-thresholds/versions.sh" "${1:?new directory}")
cp -a "$w/cut" "$w/groups"
git diff --binary 50bfd7205b^ 50bfd7205b -- lib/std/stats/order.yu | git -C "$w/groups" apply --no-index
printf '%s\n' "$w"
