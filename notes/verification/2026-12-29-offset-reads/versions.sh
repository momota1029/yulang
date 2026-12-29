# Retain the checked arithmetic, remove only its dead uses, then
# keep the original direct permutation loop as a separate case.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-argument-casts/versions.sh" "${1:?new workspace}")
copy_step() {
    local rev=$1
    cp -a "$w/$2" "$w/$3"
    git diff --binary "$rev^" "$rev" -- crates/yu-core/src crates/yu-core/tests/cps_runtime/columns.rs \
        | git -C "$w/$3" apply --no-index
}
copy_step 32adbbc8d6 finish align
copy_step 4f71af3636 align only
copy_step 1dbe2e4921 only zero
printf '%s\n' "$w"
