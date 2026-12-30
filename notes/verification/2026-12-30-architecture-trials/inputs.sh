#!/usr/bin/env bash
# Build differential inputs from the archived generators, without editing those trees.
set -euo pipefail
mkdir "${1:?new directory}"
d=$(realpath "$1")
here=$(realpath "$(dirname "$0")")
prefix=$(dirname "$here")/2026-12-30
mkdir "$d/all"
add() {
    local key=$1 script=$2 name=$3
    python3 -B "$script/cases.py" "$d/$key"
    for f in "$d/$key/"*.yu; do
        ln -s "$f" "$d/all/$name${f##*/}"
    done
}
add prior "$prefix-everyday-integration" old-
add gcd "$prefix-everyday-instructions" old-gcd-
add handler "$prefix-local-failures" old-handler-
add spine "$prefix-tree-spines" old-spine-
add wide "$prefix-integer-accumulators" old-wide-
add sum "$prefix-coprime-sums" old-sum-
add account "$prefix-range-structure-updates" old-account-
add region "$here/region" region-
add map "$here/map" map-
