# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-indexed-layout/versions.sh" "${1:?new directory}")
cp -a "$w/layout" "$w/parts"
git diff --binary c135e70795^ c135e70795 -- crates/yu-core/src | git -C "$w/parts" apply --no-index
printf '%s\n' "$w"
