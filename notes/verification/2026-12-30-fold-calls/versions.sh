# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-recursive-columns/versions.sh" "${1:?new directory}")
cp -a "$w/fold" "$w/branch"
git diff --binary 7ddc1f8541^ 7ddc1f8541 -- crates/yu-core/src | git -C "$w/branch" apply --no-index
printf '%s\n' "$w"
