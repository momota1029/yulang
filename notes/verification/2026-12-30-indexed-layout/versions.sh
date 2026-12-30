# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-indexed-sums/versions.sh" "${1:?new directory}")
cp -a "$w/fields" "$w/layout"
git diff --binary a7593c0525^ a7593c0525 -- crates/yu-core/src | git -C "$w/layout" apply --no-index
printf '%s\n' "$w"
