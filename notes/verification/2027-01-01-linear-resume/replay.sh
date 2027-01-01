#!/usr/bin/env bash
# Run at the checkout root. Use a new output directory and two logical CPUs.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
unset YUAMI_STANDARD_HEADERS
here=$(realpath "$(dirname "$0")")
mkdir "$1"
out=$(realpath "$1")
work=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/base-src" "$work/new-src"
base=b6087b862a965ea6067dd290dfdd829bb9263b9c
implementation=66d1bc432f5ef6ab634edc8562732b1629071bfd
git archive "$base" | tar xf - -C "$work/base-src"
git archive "$base" | tar xf - -C "$work/new-src"
git diff "$implementation~2" "$implementation" -- crates/yu-core/src/effect/nominal/syntax/script/cps |
    git -C "$work/new-src" apply -
python3 -B "$here/inputs.py" "$work/cases"
bash "$here/compare.sh" "$work" prepare
for v in before after latest normal; do
    features=syntax,pdf
    if [[ $v == before || $v == latest ]]; then features+=,jit; fi
    src=$work/base-src
    if [[ $v == latest || $v == normal ]]; then src=$work/new-src; fi
    export CARGO_TARGET_DIR="$work/$v/target"
    (cd "$src" && cargo build --release --locked -j6 -p yu-core --features "$features" --lib --bin yuami)
    cp "$CARGO_TARGET_DIR/release/yuami" "$work/$v/yuami"
    bash "$here/drivers.sh" "$work" "$v"
    bash "$here/compare.sh" "$work" "$v"
    rm -r -- "$CARGO_TARGET_DIR"
done
python3 -B "$here/summarize.py" "$work" >"$out/check.tsv"
cp "$work/before/probe.tsv" "$out/old.tsv"
cp "$work/normal/probe.tsv" "$out/new.tsv"
python3 -B "$here/../2027-01-01-unified-vm/check.py" "$work" >"$out/cli.tsv"
bash "$here/timing.sh" "$work" "$out" "$2" "$3"
python3 -B "$here/results.py" "$out" > "$out/results.tsv"
bash "$here/timing.sh" "$work" "$out" "$2" "$3" recheck
python3 -B "$here/results.py" "$out/recheck" recheck > "$out/recheck/results.tsv"
