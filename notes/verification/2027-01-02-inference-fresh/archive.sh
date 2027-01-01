#!/usr/bin/env bash
# Reconstruct the two original measured trees from the patches on main.
set -euo pipefail
W=notes/verification/2027-01-02-inference-fresh
base=b74aed17ecf7d4f6f551196cc8e1649d66e3c65a
published=f4cc868e224cf72b6b7bd56a8ef4d4e61f2f986b
mapped=bcb2b02d14a3131dd933558142308760e3223637
graph=4621836ea4bf961c4f295c042470c4bbad9ae629
trial=fc51659822be0c5b2008d2196a70a8f2b4a3cd2a
graph_tree=35b6de61bb5a71330e00c692def48b7446aabb0b
trial_tree=32a130994cbf43fbbabae8b0e58fce1aa518470b
case ${1:?measured revision} in
    "$base") exec git archive "$base" ;;
    "$graph"|"$trial") ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
git diff --binary --no-ext-diff --no-textconv --no-renames "$published" "$mapped" |
    git apply --cached --whitespace=nowarn
tree=$(git write-tree)
test "$tree" = "$graph_tree"
if [[ $1 == "$trial" ]]; then
    git apply --cached --unidiff-zero "$W/bindings.patch"
    tree=$(git write-tree)
    test "$tree" = "$trial_tree"
fi
git archive "$tree"
