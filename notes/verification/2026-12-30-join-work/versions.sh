# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-glyph-steps/versions.sh" "${1:?new directory}")
cp -a "$w/draw" "$w/joins"
git diff --binary 023a6f08e2^ 023a6f08e2 -- crates/yu-core/src | git -C "$w/joins" apply --no-index
printf '%s\n' "$w"
