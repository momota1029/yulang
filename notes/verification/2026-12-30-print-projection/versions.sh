# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-print-languages/versions.sh" "${1:?new directory}")
cp -a "$w/full" "$w/projected"
git diff --binary e3f1a3c954^ e3f1a3c954 -- crates/yu-core/src crates/yu-core/tests/cli_cps/cache.rs | git -C "$w/projected" apply --no-index
printf '%s\n' "$w"
