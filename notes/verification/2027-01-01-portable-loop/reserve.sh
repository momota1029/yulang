#!/usr/bin/env bash
# First execution, system allocator. No timing.
set -euo pipefail
d=$(realpath "$1")
out=$(realpath "$2")
runner=$(realpath "$3")
observe=$(realpath "$4")
here=$(realpath "$(dirname "$0")")
mkdir "$out"
for group in paths cases streams examples; do
    case $group in
        paths) src=$d/paths/cases ;;
        examples) src=$here/examples ;;
        *) src=$d/$group ;;
    esac
    "$runner" "$src/"*.yu >"$out/$group.tsv"
    "$observe" "$src/"*.yu >"$out/$group-registers.tsv"
done
