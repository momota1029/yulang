# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-guarded-lookup/versions.sh" "${1:?new directory}")
cp -a "$w/column" "$w/clear"
git diff --binary 2078a88ad6^ 2078a88ad6 -- crates/yu-core/src | git -C "$w/clear" apply --no-index
printf '%s\n' "$w"
