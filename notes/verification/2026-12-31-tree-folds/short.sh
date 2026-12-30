#!/usr/bin/env bash
# Include unhandled callbacks, small inputs and failures late in a traversal.
set -euo pipefail
d=$(realpath "$1")
cpu=$2
here=$(realpath "$(dirname "$0")")
dir=$d/short
mkdir -p "$dir/cases"
ln -s "$d"/run-{base,before,plain,jit} "$dir"
for path in "$d"/compare/*.out; do
    if [[ $(basename "$path") != prior-* ]]; then
        ln -s "$path" "${path%.out}.yu" "$dir/cases/"
    fi
done
bash "$here/../2026-12-30-map-and-text/time.sh" "$dir" "$cpu" paired
