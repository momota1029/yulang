# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-recursive-window/versions.sh" "${1:?new directory}")
cp -a "$w/rolling" "$w/minus"
git diff --binary 2ccea8371b^ 2ccea8371b -- crates/yu-core/src | git -C "$w/minus" apply --no-index
printf '%s\n' "$w"
