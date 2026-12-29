# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-search-thresholds/versions.sh" "${1:?new directory}")
cp -a "$w/retry" "$w/near"
git diff --binary 58de563563^ 58de563563 -- crates/yu-core/src | git -C "$w/near" apply --no-index
printf '%s\n' "$w"
