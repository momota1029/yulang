# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-print-images/versions.sh" "${1:?new directory}")
cp -a "$w/bytes" "$w/scalars"
git diff --binary 9c25e046a8^ 9c25e046a8 -- crates/yu-core/src | git -C "$w/scalars" apply --no-index
printf '%s\n' "$w"
