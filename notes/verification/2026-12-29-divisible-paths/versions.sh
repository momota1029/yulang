# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-remainder-tests/versions.sh" "${1:?new directory}")
cp -a "$w/test" "$w/exact"
git diff --binary 2c72686a2f^ 2c72686a2f -- crates/yu-core/src | git -C "$w/exact" apply --no-index
printf '%s\n' "$w"
