#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
cp "$here/ordered.ml" "$d/"
(cd "$d" && ocamlopt -I +unix unix.cmxa ordered.ml -o ordered)
echo "case,session,run,ns" >"$out/ordered.csv"
cd "$d/cases"
for session in 0 1 2; do
    /usr/bin/time -a -o "$out/meter.tsv" -f "ocaml-$session\t%e\t%x" \
        timeout 35 taskset -c "$3" "$d/ordered" "$session" >>"$out/ordered.csv"
done
python3 -B "$here/ordered.py" "$out/ordered.csv" >"$out/ordered.txt"
