#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
dict=$here/../2026-12-31-map-construction
d=$(realpath "$1")
out=$(realpath "$2")
cpu=$3
mkdir "$d/arrays" "$d/recheck"
ln -s "$d/run-base" "$d/run-jit" "$d/cases" "$d/arrays/"
# Keep the caller and arithmetic identical. Only the collection and trim differ.
sed -e '/^(\* Removing/,/^let scalar_case/c\
let trim items = Array.sub items 1 (Array.length items - 2)\
let scalar_case = function' \
    -e 's/List\.init/Array.init/g;s/List\.map/Array.map/g;s/List\.fold_left/Array.fold_left/g' \
    "$here/peer.ml" >"$d/arrays/peer.ml"
(cd "$d/arrays" && ocamlopt -I +unix unix.cmxa peer.ml -o run-ocaml)
/usr/bin/time -a -o "$out/meter.tsv" -f 'arrays\t%e\t%x' timeout 150 taskset -c "$cpu" \
    python3 -B "$here/compare.py" "$d/arrays" >"$out/arrays.csv"
python3 -B "$here/compare.py" "$out/arrays.csv" >"$out/arrays.txt"
mkdir "$d/recheck/cases"
ln -s "$d/run-base" "$d/run-jit" "$d/recheck/"
cp "$d/dict/cases/"{literal,probe}.{yu,out} "$d/recheck/cases/"
/usr/bin/time -a -o "$out/meter.tsv" -f 'recheck\t%e\t%x' timeout 110 taskset -c "$cpu" \
    python3 -B "$dict/compare.py" "$d/recheck" --read >"$out/recheck.csv"
python3 -B "$dict/compare.py" "$out/recheck.csv" --read >"$out/recheck.txt"
