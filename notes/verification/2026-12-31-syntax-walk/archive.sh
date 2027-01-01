#!/usr/bin/env bash
# Recreate the measured source tree from commits reachable on main.
# The original IDs identify the runs. Only the two public inputs are read.
set -euo pipefail
case ${1:?measured revision} in
  750b3388c6*) exec git archive 750b3388c6 ;;
  5264dbff17*) base=750b3388c6 source=5e2183c653 expected=9ebb5ae816ddae010617d26ce3b0348d91e6a882 ;;
  e6a1d4eda0*) base=750b3388c6 source=ee651a1137 expected=eb9bc2a18a86f0324498d0460aaf17b0cc7b3037 ;;
  6532e546a1*) base=6d8a6e73cd source=9188dc1473 expected=e537c8c6db2c9489fe29d62b1612ca7768593b9e ;;
  55ee3df5f3*) base=6d8a6e73cd source=ddbbbc1a49 expected=b5e2ed9005f83c19d50d9ddfb3d4c7bdd1c0a895 ;;
  baea9e151f*) base=6d8a6e73cd source=6d39c960c5 expected=7a2fd576c28455144a19607333a6d67b87fab757 ;;
  0230fa5f7b*) base=896d4d335e source=e63f29f33f expected=c2bedc9f17e6a8d60383c3f7744489d509bbec1f ;;
  6bd6fc74c1*) base=896d4d335e source=6df4168960 expected=afe26ad5126ce54c1a843429f084120da37278cc ;;
  969a1f6597*) base=89af90b238 source=79413860c7 expected=9385414779cf0bf2fc6ef8154be312fabd402631 ;;
  8a3c07c40c*) base=89af90b238 source=7b6b93e06b expected=3a24271c8389e86a628055383c393c6201c4cc01 ;;
  f5dfabf1b3*) base=89af90b238 source=d69430df5e expected=4e1d76a89c2aed31585e97163d66f2ad14e7ce5e ;;
  *) echo "Unknown measured revision $1" >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
git diff --binary --no-ext-diff --no-textconv 35b1a6fb40 "$source" | git apply --cached --whitespace=nowarn
tree=$(git write-tree)
if [[ $tree != "$expected" ]]; then
    echo "Unexpected tree for $1: $tree" >&2
    exit 1
fi
git archive "$tree"
