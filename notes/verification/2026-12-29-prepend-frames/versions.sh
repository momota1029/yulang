# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-integer-lists/versions.sh" "${1:?new directory}")
cp -a "$w/chunks" "$w/search"
git diff --binary fb75eaf32a^ fb75eaf32a -- crates/yu-core/src | git -C "$w/search" apply --no-index
printf '%s\n' "$w"
