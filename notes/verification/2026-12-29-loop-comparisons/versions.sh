# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-native-indexed-loops/versions.sh" "${1:?new directory}")
cp -a "$w/buffers" "$w/guards"
git diff --binary 5b25f59836^ 5b25f59836 -- crates/yu-core/src | git -C "$w/guards" apply --no-index
printf '%s\n' "$w"
