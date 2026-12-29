# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-native-read-ranges/versions.sh" "${1:?new directory}")
cp -a "$w/dynamic" "$w/limit"
git diff --binary e76a513a18^ e76a513a18 -- lib/std/stats/order.yu | git -C "$w/limit" apply --no-index
printf '%s\n' "$w"
