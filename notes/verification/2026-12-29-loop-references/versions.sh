# The timing workers use the paired version as built for the preceding experiment.
set -euo pipefail
v=$(realpath notes/verification)
w=$(bash "$v/2026-12-29-ordered-steps/versions.sh" "${1:?new workspace}")
cp -a "$w/paired" "$w/cells"
git diff --binary 71b9540eec^ 71b9540eec -- crates/yu-core/src \
    | git -C "$w/cells" apply --no-index
printf '%s\n' "$w"
