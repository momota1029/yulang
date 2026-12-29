# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-wide-rows/versions.sh" "${1:?new directory}")
cp -a "$w/wider" "$w/rolling"
git diff --binary 7756fda4bd^ 7756fda4bd -- crates/yu-core/src | git -C "$w/rolling" apply --no-index
printf '%s\n' "$w"
