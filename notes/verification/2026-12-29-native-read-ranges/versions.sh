# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-order-and-ranks/versions.sh" "${1:?new directory}")
cp -a "$w/current" "$w/dynamic"
git diff --binary 7f1c5f7ad8^ 7f1c5f7ad8 -- crates/yu-core/src | git -C "$w/dynamic" apply --no-index
printf '%s\n' "$w"
