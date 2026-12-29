# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-wide-rows/versions.sh" "${1:?new directory}")
cp -a "$w/wider" "$w/fold"
git diff --binary c2f7e7d7a3^ c2f7e7d7a3 -- crates/yu-core/src | git -C "$w/fold" apply --no-index
printf '%s\n' "$w"
