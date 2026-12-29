# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-flat-index/versions.sh" "${1:?new directory}")
cp -a "$w/part" "$w/book"
git diff --binary 9f750a6f10^ 9f750a6f10 -- lib/std/yumark/typeset.yu | git -C "$w/book" apply --no-index
printf '%s\n' "$w"
