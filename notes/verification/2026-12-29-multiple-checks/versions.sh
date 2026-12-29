# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-packed-checks/versions.sh" "${1:?new directory}")
cp -a "$w/guards" "$w/many"
git diff --binary 6ec7ce5b3d^ 6ec7ce5b3d -- crates/yu-core/src | git -C "$w/many" apply --no-index
printf '%s\n' "$w"
