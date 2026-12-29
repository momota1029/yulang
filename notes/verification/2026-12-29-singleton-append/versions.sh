# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-list-walks/versions.sh" "${1:?new directory}")
cp -a "$w/fields" "$w/flat"
git diff --binary 6f3d8d96a1^ 6f3d8d96a1 -- crates/yu-core/src | git -C "$w/flat" apply --no-index
printf '%s\n' "$w"
