# Apply only the code change to the measured typed version.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-typed-selection/versions.sh" "${1:?new workspace}")
cp -a "$w/accept" "$w/ends"
git diff --binary 7f33e43e95^ 7f33e43e95 -- crates/yu-core/src \
    | git -C "$w/ends" apply --no-index
printf '%s\n' "$w"
