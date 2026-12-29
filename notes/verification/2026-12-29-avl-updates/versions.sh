# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-word-counts/versions.sh" "${1:?new directory}")
cp -a "$w/maps" "$w/cached"
git diff --binary fbcbc3cc53^ fbcbc3cc53 -- crates/yu-core/src lib/std/data/map.yu | git -C "$w/cached" apply --no-index
printf '%s\n' "$w"
