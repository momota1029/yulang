set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-formula-frames/versions.sh" "${1:?new directory}")
cp -a "$w/shape" "$w/draw"
git diff --binary db286e3d52^ db286e3d52 -- lib/std/yumark/typeset.yu | git -C "$w/draw" apply --no-index
printf '%s\n' "$w"
