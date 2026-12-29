# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-two-squares/versions.sh" "${1:?new directory}")
cp -a "$w/squares" "$w/prefix"
git diff --binary 03a66a1ac9^ 03a66a1ac9 -- crates/yu-core/src | git -C "$w/prefix" apply --no-index
printf '%s\n' "$w"
