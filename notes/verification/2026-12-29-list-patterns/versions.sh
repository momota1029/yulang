# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-singleton-append/versions.sh" "${1:?new directory}")
cp -a "$w/flat" "$w/heads"
git diff --binary 58b65e6feb^ 58b65e6feb -- crates/yu-core/src | git -C "$w/heads" apply --no-index
printf '%s\n' "$w"
