# Use the same pre-control comparison as in the timing data.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-offset-reads/versions.sh" "${1:?new workspace}")
cp -a "$w/only" "$w/paired"
git diff --binary 3556795ff1^ 3556795ff1 -- crates/yu-core/src \
    | git -C "$w/paired" apply --no-index
printf '%s\n' "$w"
