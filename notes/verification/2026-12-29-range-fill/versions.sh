# Keep the compiler, numeric dependencies and standard library identical.
set -euo pipefail
v=notes/verification
w=$(bash "$v/2026-12-29-ignored-branch/versions.sh" "${1:?new directory}")
cp -a "$w/all" "$w/fill"
git diff --binary ac191aa264^ ac191aa264 -- crates/yu-core/src | git -C "$w/fill" apply --no-index
printf '%s\n' "$w"
