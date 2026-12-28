set -euo pipefail
v=$(realpath notes/verification)
d="$v/2026-12-29-leading-spread"
w=$(bash "$v/2026-12-29-prepend-selection/versions.sh" "${1:?new workspace}")
cp -a "$w/ends" "$w/carry"
git diff --binary 72c97cc892^ 72c97cc892 -- crates/yu-core/src crates/yu-core/tests/cps_runtime/control.rs \
    | git -C "$w/carry" apply --no-index
cp -a "$w/carry" "$w/reuse"
git -C "$w/reuse" apply --no-index < "$d/reuse.patch"
printf '%s\n' "$w"
