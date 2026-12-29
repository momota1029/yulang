# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-list-patterns/versions.sh" "${1:?new directory}")
cp -a "$w/heads" "$w/cell"
git diff --binary 6377bfcee2^ 6377bfcee2 -- crates/yu-core/src | git -C "$w/cell" apply --no-index
printf '%s\n' "$w"
