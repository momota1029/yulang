# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-scalar-transfer/versions.sh" "${1:?new directory}")
cp -a "$w/scalar" "$w/step"
git diff --binary 2dd7e4b6b4^ 2dd7e4b6b4 -- crates/yu-core/src | git -C "$w/step" apply --no-index
printf '%s\n' "$w"
