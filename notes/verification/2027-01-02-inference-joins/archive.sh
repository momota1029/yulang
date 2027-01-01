#!/usr/bin/env bash
# Reconstruct the measured Rust candidate on the frozen main revision.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=9966162567233e7db1de892e9fb7750ec00057ff
if [[ ${1:?side} == before ]]; then exec git archive "$base"; fi
[[ $1 == after ]] || exit 2
tmp=$(mktemp -d -t yu-order-XXXXXXXX)
trap 'rm -r -- "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
git apply --cached --unidiff-zero "$here/order.patch"
tree=$(git write-tree)
test "$tree" = a826b4f2c1c9b76350d13e9b9593ae8c9f20f372
git archive "$tree"
