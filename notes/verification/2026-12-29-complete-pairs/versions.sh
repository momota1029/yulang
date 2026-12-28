# Compare the compiler in isolation and the two folds on the same inputs.
set -euo pipefail
v=$(realpath notes/verification)
d=$v/2026-12-29-complete-pairs
w=$(bash "$v/2026-12-29-numeric-filter/versions.sh" "${1:?new workspace}")
cp -a "$w/wide" "$w/guard"
git diff --binary 23c2c0d17a^ 23c2c0d17a -- crates/yu-core/src crates/yu-core/tests/cps_runtime/columns.rs \
    | git -C "$w/guard" apply --no-index
cp -a "$w/guard" "$w/twice"
git -C "$w/twice" apply --no-index "$d/twice.patch"
printf '%s\n' "$w"
