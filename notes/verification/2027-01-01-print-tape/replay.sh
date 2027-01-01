#!/usr/bin/env bash
# Run from the repository root. Use a new destination and a logical CPU.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset YUAMI_STANDARD_HEADERS
here=$(realpath "$(dirname "$0")")
mkdir "$1"
out=$(realpath "$1")
work=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
for ref in d2a04cf93f8ccc45d61134779c62a31670d0b38d 99c9bf0e37c8aa4b93261a3f709597059d52423e; do
    mkdir "$work/$ref"
    git archive "$ref" | tar xf - -C "$work/$ref"
    export CARGO_TARGET_DIR="$work/target"
    (cd "$work/$ref" && cargo build --locked --release -j6 -p yu-core --features syntax,pdf --lib --bin yuami)
    cp "$CARGO_TARGET_DIR/release/yuami" "$work/$ref/yuami"
    rm -r -- "$CARGO_TARGET_DIR"
done
/usr/bin/time -f 'paper\t%e\t%x' -o "$out/meter.tsv" timeout 200 taskset -c "$2" \
    python3 -B "$here/paper.py" "$work/input" "$work"/d2a04cf*/yuami "$work"/99c9bf0*/yuami >"$out/paper.csv"
