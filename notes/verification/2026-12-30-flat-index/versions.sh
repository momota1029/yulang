# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-30-render-builds/versions.sh" "${1:?new directory}")
cp -a "$w/full" "$w/part"
git diff --binary fc6a18a5ec^ fc6a18a5ec -- crates/yu-core/src | git -C "$w/part" apply --no-index
printf '%s\n' "$w"
