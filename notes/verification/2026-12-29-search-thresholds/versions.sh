# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-prepend-frames/versions.sh" "${1:?new directory}")
cp -a "$w/search" "$w/retry"
git diff --binary dd5d8ff25e^ dd5d8ff25e -- crates/yu-core/src | git -C "$w/retry" apply --no-index
printf '%s\n' "$w"
