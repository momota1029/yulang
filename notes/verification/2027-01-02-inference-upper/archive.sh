#!/usr/bin/env bash
# Reconstruct the measured Git trees even when main advanced during the run.
set -euo pipefail
V=notes/verification/2027-01-02-inference-upper
base=73181b636494b48a81826a41d3d22854161b2521
seed_tree=a4afdab5938b652396d354cad4cf64a1aec8f428
equal_tree=498c2fe8e2781467497030cb4c2d425c3cf31403
case ${1:?side} in
    before) exec git archive "$base" ;;
    seed|equal) ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
# The two blobs are part of the adopted implementation.
g=crates/yu-core/src/effect/nominal/syntax/script/rows/graph
git update-index --cacheinfo 100644,92565c77194f2c27ff2b2bf4f21b9292b55da61e,"$g/operators.rs"
git update-index --cacheinfo 100644,2e35934e944167f4e3f493599968e60f47a6cfba,"$g/upper_delta.rs"
tree=$(git write-tree)
test "$tree" = "$seed_tree"
if [[ $1 == equal ]]; then
    git apply --cached --unidiff-zero "$V/equal.patch"
    tree=$(git write-tree)
    test "$tree" = "$equal_tree"
fi
git archive "$tree"
