# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-guarded-lookup/versions.sh" "${1:?new directory}")
cp -a "$w/column" "$w/clear"
git diff --binary 5371d7f81a^ 5371d7f81a -- crates/yu-core/src | git -C "$w/clear" apply --no-index
printf '%s\n' "$w"
