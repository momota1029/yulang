#!/usr/bin/env bash
# Reconstruct the measured Git trees even when main advanced during the run.
set -euo pipefail
V=notes/verification/2027-01-02-inference-visits
base=3ba0735159dfe9ada70ed7be7c8e211efcb28425
graph_tree=ccfec50410f3a89291462b0618f24248516d7f93
final_tree=97d85f256fcca9b148b84402dd61503390b91aa6
case ${1:?side} in
    control) exec git archive "$base" ;;
    graph|final) ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
git apply --cached --unidiff-zero "$V/graph.patch"
tree=$(git write-tree)
test "$tree" = "$graph_tree"
if [[ $1 == final ]]; then
    git apply --cached --unidiff-zero "$V/infix.patch"
    tree=$(git write-tree)
    test "$tree" = "$final_tree"
fi
git archive "$tree"
