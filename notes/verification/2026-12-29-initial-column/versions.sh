# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-native-indexed-loops/versions.sh" "${1:?new directory}")
cp -a "$w/buffers" "$w/first"
git diff --binary 34ad627e3d^ 34ad627e3d -- crates/yu-core/src | git -C "$w/first" apply --no-index
printf '%s\n' "$w"
