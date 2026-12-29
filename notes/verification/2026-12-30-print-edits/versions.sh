# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-scalar-images/versions.sh" "${1:?new directory}")
cp -a "$w/scalars" "$w/edits"
git diff --binary e703969e5c^ e703969e5c -- crates/yu-core/src crates/yu-core/tests/cli_cps/cache.rs | git -C "$w/edits" apply --no-index
printf '%s\n' "$w"
