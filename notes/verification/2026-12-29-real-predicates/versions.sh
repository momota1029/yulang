# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-range-calls/versions.sh" "${1:?new directory}")
cp -a "$w/batch" "$w/local"
git diff --binary a996ba50c5^ a996ba50c5 -- crates/yu-core/src | git -C "$w/local" apply --no-index
printf '%s\n' "$w"
