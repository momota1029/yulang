set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-conditional-counts/versions.sh" "${1:?new workspace}")
cp -a "$w/masked" "$w/resolve"
git diff --binary 6487535510^ 6487535510 -- crates/yu-core/src \
    | git -C "$w/resolve" apply --no-index
printf '%s\n' "$w"
