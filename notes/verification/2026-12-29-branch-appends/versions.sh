# Add only the last-use change to the checked selection compiler.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-complete-pairs/versions.sh" "${1:?new workspace}")
cp -a "$w/guard" "$w/jump"
git diff --binary 914737c499^ 914737c499 -- crates/yu-core/src crates/yu-core/tests/cps_runtime/columns.rs \
    | git -C "$w/jump" apply --no-index
printf '%s\n' "$w"
