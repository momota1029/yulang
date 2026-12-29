# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-fold-calls/versions.sh" "${1:?new directory}")
cp -a "$w/branch" "$w/input"
git diff --binary 991d4d4a51^ 991d4d4a51 -- crates/yu-core/src | git -C "$w/input" apply --no-index
printf '%s\n' "$w"
