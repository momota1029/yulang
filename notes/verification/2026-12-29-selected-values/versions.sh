# Start with both the previous comparison and its accepted plan.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-selected-rows/versions.sh" "${1:?new workspace}")
cp -a "$w/typed" "$w/join"
git diff --binary 0723e88f9b^ 0723e88f9b -- crates/yu-core/src crates/yu-core/tests/cps_runtime/columns.rs \
    | git -C "$w/join" apply --no-index
printf '%s\n' "$w"
