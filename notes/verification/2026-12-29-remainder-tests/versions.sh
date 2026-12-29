# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-real-predicates/versions.sh" "${1:?new directory}")
cp -a "$w/local" "$w/test"
git diff --binary fc02ff1604^ fc02ff1604 -- crates/yu-core/src | git -C "$w/test" apply --no-index
printf '%s\n' "$w"
