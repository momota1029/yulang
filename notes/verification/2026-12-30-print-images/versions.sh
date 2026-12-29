# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-formula-frames/versions.sh" "${1:?new directory}")
cp -a "$w/shape" "$w/bytes"
git diff --binary 0558ffe74a^ 0558ffe74a -- crates/yu-core/src crates/yu-core/tests/cli_cps/cache.rs | git -C "$w/bytes" apply --no-index
printf '%s\n' "$w"
