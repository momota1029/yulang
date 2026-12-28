# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-indexed-gather/versions.sh" "${1:?new directory}")
cp -a "$w/joint" "$w/columns"
git diff --binary 0688c1523e^ 0688c1523e -- crates/yu-core/src | git -C "$w/columns" apply --no-index
printf '%s\n' "$w"
