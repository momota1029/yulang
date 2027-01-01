#!/usr/bin/env bash
# Pass a new output directory and two CPUs. Leave the source tree untouched.
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
mkdir "$1"
out=$(realpath "$1")
work=$(mktemp -d "$out/tmp.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here"/{driver.c,walk.c,walk.ml} "$work/"
cd "$work"
for tool in gcc clang; do
    "$tool" -O3 -c walk.c -o "$tool.o"
    "$tool" -O3 driver.c "$tool.o" -o "$tool-bin"
done
ocamlopt -O3 unix.cmxa walk.ml -o ml-bin
printf 'cpu\tlanguage\tsteps\ttrial\tns\tresult\n' > "$out/samples.tsv"
measure() {
    local label=$1
    shift
    taskset -c "$cpu" "$@" > records
    while read -r n k ns value; do
        printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$cpu" "$label" "$n" "$k" "$ns" "$value"
    done < records >> "$out/samples.tsv"
}
for cpu in "$2" "$3"; do
    measure gcc ./gcc-bin
    measure clang ./clang-bin
    measure ocaml ./ml-bin
    measure node node "$here/walk.cjs"
    measure python python3 -B "$here/walk.py"
done
python3 -B "$here/report.py" "$out/samples.tsv" > "$out/results.tsv"
