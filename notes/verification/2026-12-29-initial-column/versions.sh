# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-native-indexed-loops/versions.sh" "${1:?new directory}")
cp -a "$w/buffers" "$w/first"
git diff --binary d16f65e497^ d16f65e497 -- crates/yu-core/src | git -C "$w/first" apply --no-index
printf '%s\n' "$w"
