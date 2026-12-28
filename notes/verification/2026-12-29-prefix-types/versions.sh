# Rebuild the checked-prefix change and the broader prepend experiment.
set -euo pipefail
v=$(realpath notes/verification)
d=$v/2026-12-29-prefix-types
w=$(bash "$v/2026-12-29-branch-appends/versions.sh" "${1:?new workspace}")
cp -a "$w/jump" "$w/scoped"
git diff --binary 9ea733c681^ 9ea733c681 -- crates/yu-core/src \
    | git -C "$w/scoped" apply --no-index
cp -a "$w/scoped" "$w/retain"
git -C "$w/retain" apply --no-index "$d/first.patch"
printf '%s\n' "$w"
