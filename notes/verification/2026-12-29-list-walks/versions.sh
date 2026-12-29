# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-word-counts/versions.sh" "${1:?new directory}")
cp -a "$w/maps" "$w/fields"
git diff --binary 2c74a3fcbf^ 2c74a3fcbf -- crates/yu-core/src | git -C "$w/fields" apply --no-index
printf '%s\n' "$w"
