# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-repeated-search/versions.sh" "${1:?new directory}")
cp -a "$w/near" "$w/batch"
git diff --binary 4f84cdc21f^ 4f84cdc21f -- crates/yu-core/src | git -C "$w/batch" apply --no-index
printf '%s\n' "$w"
