set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-glyph-steps/versions.sh" "${1:?new directory}")
cp -a "$w/draw" "$w/fences"
git diff --binary 326b34b249^ 326b34b249 -- lib/std/yumark/typeset.yu | git -C "$w/fences" apply --no-index
printf '%s\n' "$w"
