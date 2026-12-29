# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-glyph-steps/versions.sh" "${1:?new directory}")
cp -a "$w/draw" "$w/choice"
git diff --binary 71e393e62d^ 71e393e62d -- crates/yu-core/src | git -C "$w/choice" apply --no-index
printf '%s\n' "$w"
