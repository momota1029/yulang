#!/usr/bin/env bash
# Only the driver is rebuilt. Keep both libraries and all .yu inputs unchanged.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
orig=$here/../2026-12-31-first-vm
dispatch=$here/../2026-12-31-portable-dispatch
export FIRST=$here/../2026-12-31-first-traversal
d=$(realpath "$1")
out=$(realpath "$2")
c=$d/cluster
mkdir -p "$c/paths"
ln -s "$d/cases" "$c/cases"
ln -s "$d/paths/cases" "$c/paths/cases"
ln -s "$d/run-cold-base" "$c/run-cold-base"
export ORDER=$c/order.txt
python3 -B "$here/order.py" "$d" >"$ORDER"
wc -l "$ORDER"
sed -e 's/^here=.*/here=$FIRST/' \
    -e 's/^rustc /rustc -C "link-arg=-Wl,--symbol-ordering-file=$ORDER" /' \
    "$FIRST/cold-link.sh" >"$c/link.sh"
bash "$c/link.sh" "$d/target/release" "$c/run-cold-jit"
for v in base jit; do ln -s "$c/run-cold-$v" "$c/paths/run-cold-$v"; done
bash "$orig/trace.sh" "$c" "$3" jit >"$out/cluster.tsv"
for cpu in "$3" "$4"; do
    folder=$out/cpu$cpu
    mkdir "$folder"
    bash "$dispatch/measure.sh" "$c" "$folder" "$cpu" first cold
    for job in first cold; do
        python3 -B "$orig/balance.py" "$folder/$job.csv" >"$folder/$job-balanced.txt"
        tail -1 "$folder/$job-balanced.txt"
    done
done
