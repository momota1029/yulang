# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-outline-fields/versions.sh" "${1:?new directory}")
cp -a "$w/book" "$w/fields"
git diff --binary 18961ed307^ 18961ed307 -- crates/yu-core/src | git -C "$w/fields" apply --no-index
printf '%s\n' "$w"
