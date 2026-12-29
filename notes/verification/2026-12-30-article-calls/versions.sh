# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-outline-fields/versions.sh" "${1:?new directory}")
cp -a "$w/book" "$w/article"
git diff --binary 7152e1c42c^ 7152e1c42c -- lib/std/yumark/typeset.yu | git -C "$w/article" apply --no-index
printf '%s\n' "$w"
