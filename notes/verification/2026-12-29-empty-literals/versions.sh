# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-repeated-search/versions.sh" "${1:?new directory}")
cp -a "$w/search" "$w/empty"
git diff --binary 0918313d78^ 0918313d78 -- crates/yu-core/src | git -C "$w/empty" apply --no-index
printf '%s\n' "$w"
