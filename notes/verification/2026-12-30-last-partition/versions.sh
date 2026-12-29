# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-selected-levels/versions.sh" "${1:?new directory}")
cp -a "$w/groups" "$w/last"
git diff --binary 6827e8c4bf^ 6827e8c4bf -- lib/std/stats/order.yu | git -C "$w/last" apply --no-index
printf '%s\n' "$w"
