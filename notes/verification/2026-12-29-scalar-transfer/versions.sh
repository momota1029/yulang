# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-integer-lists/versions.sh" "${1:?new directory}")
cp -a "$w/ordinary" "$w/scalar"
git diff --binary 5b8c2e15d1^ 5b8c2e15d1 -- crates/yu-core/src | git -C "$w/scalar" apply --no-index
printf '%s\n' "$w"
