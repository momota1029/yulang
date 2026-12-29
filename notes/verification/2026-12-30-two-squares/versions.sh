# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-integer-powers/versions.sh" "${1:?new directory}")
cp -a "$w/power" "$w/squares"
git diff --binary b3e5a57148^ b3e5a57148 -- crates/yu-core/src | git -C "$w/squares" apply --no-index
printf '%s\n' "$w"
