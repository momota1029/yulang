# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-branching-tails/versions.sh" "${1:?new directory}")
cp -a "$w/cycles" "$w/stack"
git diff --binary dbde240691^ dbde240691 -- crates/yu-core/src | git -C "$w/stack" apply --no-index
printf '%s\n' "$w"
