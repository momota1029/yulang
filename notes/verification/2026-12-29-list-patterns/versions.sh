# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-singleton-append/versions.sh" "${1:?new directory}")
cp -a "$w/flat" "$w/heads"
git diff --binary 9cc7d09515^ 9cc7d09515 -- crates/yu-core/src | git -C "$w/heads" apply --no-index
printf '%s\n' "$w"
