#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
root=$(realpath "$1")/plain
v=$2
out=$(realpath "$3")
for x in 64 192 576 1024; do
    bash "$here/slide.sh" "$here/.." "$root/target/release" "$root/$v-$x" "$x"
done
python3 -B "$here/delta.py" "$root/$v-"{64,192,576,1024} > "$out/delta-$v.tsv"
python3 -B "$here/inspect.py" "$root/$v-"{64,192,576,1024} > "$out/layout-$v.tsv"
