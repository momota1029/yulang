# Use the published two-update and reference code as measured.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-loop-references/versions.sh" "${1:?new workspace}")
cp -a "$w/cells" "$w/accept"
git diff --binary 564b487984^ 564b487984 -- crates/yu-core/src \
    | git -C "$w/accept" apply --no-index
printf '%s\n' "$w"
