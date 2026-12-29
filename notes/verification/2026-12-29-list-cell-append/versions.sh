# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-list-patterns/versions.sh" "${1:?new directory}")
cp -a "$w/heads" "$w/cell"
git diff --binary af62e5887e^ af62e5887e -- crates/yu-core/src | git -C "$w/cell" apply --no-index
printf '%s\n' "$w"
