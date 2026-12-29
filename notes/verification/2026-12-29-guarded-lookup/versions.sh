# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-state-induction/versions.sh" "${1:?new directory}")
cp -a "$w/step" "$w/column"
git diff --binary 13b478e14b^ 13b478e14b -- crates/yu-core/src | git -C "$w/column" apply --no-index
printf '%s\n' "$w"
