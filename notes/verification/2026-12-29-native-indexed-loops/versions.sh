# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-indexed-loops/versions.sh" "${1:?new directory}")
cp -a "$w/columns" "$w/buffers"
git diff --binary 2c65509bc0^ 2c65509bc0 -- crates/yu-core/src | git -C "$w/buffers" apply --no-index
printf '%s\n' "$w"
