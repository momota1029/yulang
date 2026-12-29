# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-list-patterns/versions.sh" "${1:?new directory}")
cp -a "$w/heads" "$w/window"
git diff --binary b960ab2916^ b960ab2916 -- crates/yu-core/src | git -C "$w/window" apply --no-index
printf '%s\n' "$w"
