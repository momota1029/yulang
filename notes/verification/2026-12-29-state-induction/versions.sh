# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-scalar-transfer/versions.sh" "${1:?new directory}")
cp -a "$w/scalar" "$w/step"
git diff --binary 673c74abc7^ 673c74abc7 -- crates/yu-core/src | git -C "$w/step" apply --no-index
printf '%s\n' "$w"
