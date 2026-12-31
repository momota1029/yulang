#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out=$(realpath "$2")
cp "$here/peer.ml" "$d/"
(cd "$d" && ocamlopt -I +unix unix.cmxa peer.ml -o peer)
echo "case,session,run,ns" >"$out/peer.csv"
cd "$d/cases"
for session in 0 1 2; do
    /usr/bin/time -a -o "$out/meter.tsv" -f "ocaml-$session\t%e\t%x" \
        timeout 35 taskset -c "$3" "$d/peer" "$session" >>"$out/peer.csv"
done
python3 -B "$here/peer.py" "$out/peer.csv" >"$out/peer.txt"
