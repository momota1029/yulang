# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-cursor-words/versions.sh" "${1:?new directory}")
cp -a "$w/streams" "$w/builder"
git diff --binary 9d6564d405^ 9d6564d405 -- crates/yu-core/src | git -C "$w/builder" apply --no-index
printf '%s\n' "$w"
