# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-recursive-window/versions.sh" "${1:?new directory}")
cp -a "$w/rolling" "$w/reuse135"
git diff --binary 20225a79bf^ 20225a79bf -- crates/yu-core/src | git -C "$w/reuse135" apply --no-index
printf '%s\n' "$w"
