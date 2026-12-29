# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-initial-column/versions.sh" "${1:?new directory}")
cp -a "$w/first" "$w/all"
git diff --binary 14e12b6abe^ 14e12b6abe -- crates/yu-core/src | git -C "$w/all" apply --no-index
cp -a "$w/all" "$w/unused"
git diff --binary 12965141b3^ 12965141b3 -- crates/yu-core/src | git -C "$w/unused" apply --no-index
printf '%s\n' "$w"
