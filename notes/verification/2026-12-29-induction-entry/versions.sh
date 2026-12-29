# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-visible-guards/versions.sh" "${1:?new directory}")
cp -a "$w/clear" "$w/guard"
git diff --binary 807b332b0d^ 807b332b0d -- crates/yu-core/src | git -C "$w/guard" apply --no-index
printf '%s\n' "$w"
