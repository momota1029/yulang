#!/usr/bin/env bash
# From the repository root on Linux x86-64. Give a new result directory and two CPUs.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
unset YUAMI_STANDARD_HEADERS
here=$(realpath "$(dirname "$0")")
prev=$here/../2027-01-01-vm-paths
place=$here/../2027-01-01-vm-placement
mkdir "$1"
out=$(realpath "$1")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
base=d2a04cf93f8ccc45d61134779c62a31670d0b38d
candidate=${4:-99c9bf0e37c8aa4b93261a3f709597059d52423e}
mkdir "$d/base-src" "$d/current-src"
git archive "$base" | tar xf - -C "$d/base-src"
git archive "$candidate" | tar xf - -C "$d/current-src"
bash "$place/prepare.sh" "$d"
python3 -B "$prev/special.py" "$d"
python3 -B "$here/coverage.py" "$d"
bash "$here/probe.sh" "$d" "$base" old >"$out/old.tsv"
bash "$here/probe.sh" "$d" "$candidate" new >"$out/new.tsv"
python3 -B "$here/summary.py" "$out" >"$out/counts.tsv"
for v in before after latest normal; do
    src=$d/base-src
    if [[ $v == latest || $v == normal ]]; then src=$d/current-src; fi
    features=syntax,pdf
    if [[ $v == before || $v == latest ]]; then features+=,jit; fi
    export CARGO_TARGET_DIR=$d/$v/target
    (cd "$src" && cargo build --locked --release -j6 -p yu-core --features "$features" --lib --bin yuami)
    cp "$CARGO_TARGET_DIR/release/yuami" "$d/$v/yuami"
    bash "$place/link.sh" "$d/$v" base both
    bash "$here/reports.sh" "$d" "$v"
    rm -r -- "$CARGO_TARGET_DIR"
done
python3 -B "$here/verify.py" "$d" >"$out/reports.tsv"
python3 -B "$here/check.py" "$d" >"$out/check.tsv"
bash "$here/compare.sh" "$d" "$out" "$2" "$3"
bash "$here/launch.sh" "$d" "$out" "$2" "$3"
