# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-cursor-words/versions.sh" "${1:?new directory}")
cp -a "$w/streams" "$w/builder"
git diff --binary bb036691da^ bb036691da -- crates/yu-core/src | git -C "$w/builder" apply --no-index
printf '%s\n' "$w"
