#!/usr/bin/env bash
# The same inputs, separate runners with and without JIT.
set -euo pipefail
d=$(realpath "$1")
for folder in cases control; do ln -s "$d/$folder" "$d/plain/$folder"; done
for group in paths branches dense; do
    mkdir "$d/plain/$group"
    ln -s "$d/$group/cases" "$d/plain/$group/cases"
    for bin in run-{,cold-}{base,jit}; do
        ln -s "$d/plain/$bin" "$d/plain/$group/$bin"
        if [[ $group == paths ]]; then ln -s "$d/$bin" "$d/paths/$bin"; fi
    done
done
