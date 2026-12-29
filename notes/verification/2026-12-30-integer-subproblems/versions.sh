# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-remainder-tests/versions.sh" "${1:?new directory}")
cp -a "$w/test" "$w/layer"
git diff --binary 07e7dde525^ 07e7dde525 -- crates/yu-core/src | git -C "$w/layer" apply --no-index
printf '%s\n' "$w"
