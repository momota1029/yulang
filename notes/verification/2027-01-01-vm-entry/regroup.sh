#!/usr/bin/env bash
# Apply the same ordering procedure to the final library.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
trace=$(realpath "$3")
c=$d/regroup
mkdir -p "$c/paths"
ln -s "$d/cases" "$c/cases"
ln -s "$d/paths/cases" "$c/paths/cases"
ln -s "$d/target" "$c/target"
ln -s "$d/run-cold-jit" "$c/run-cold-base"
ln -s "$trace" "$c/trace-base"
bash "$here/layout.sh" "$c" "$out" "$4" "$5"
