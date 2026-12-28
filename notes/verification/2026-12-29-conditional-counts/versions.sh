# Add only the measured sources to the published list-selection build.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-prepend-selection/versions.sh" "${1:?new workspace}")
step() {
    local rev=$1
    cp -a "$w/$2" "$w/$3"
    git diff --binary "$rev^" "$rev" -- crates/yu-core/src | git -C "$w/$3" apply --no-index
}
step 49a6d9a176 ends tally
step 73cfb053b1 tally masked
printf '%s\n' "$w"
