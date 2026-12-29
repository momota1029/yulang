# Only the changes to the library are applied on top of the fixed compiler.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-initial-column/versions.sh" "${1:?new directory}")
cp -a "$w/first" "$w/ascending"
git diff --binary 103ec6e9db^ 103ec6e9db -- lib/std/stats/order.yu | git -C "$w/ascending" apply --no-index
printf '%s\n' "$w"
