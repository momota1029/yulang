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
base=5a32b6e46e9a5fa81a7525d6c892342806358a1a
implementation=c2329e6de376d3e4f1b6787c83dd83be4948e707
git archive "$base" | tar xf - -C "$work/base-src"
git archive "$base" | tar xf - -C "$work/new-src"
git diff "$implementation~1" "$implementation" -- crates/yu-core/src/effect/nominal/syntax/script/cps |
    git -C "$work/new-src" apply -
bash "$here/check.sh" "$work" prepare
for v in before after latest normal; do
    features=syntax,pdf
    if [[ $v == before || $v == latest ]]; then features+=,jit; fi
    src=$work/base-src
    if [[ $v == latest || $v == normal ]]; then src=$work/new-src; fi
    export CARGO_TARGET_DIR="$work/$v/target"
    (cd "$src" && cargo build --release --locked -j6 -p yu-core --features "$features" --lib --bin yuami)
    cp "$CARGO_TARGET_DIR/release/yuami" "$work/$v/yuami"
    bash "$here/check.sh" "$work" "$v"
    rm -r -- "$CARGO_TARGET_DIR"
done
python3 -B "$here/permutations.py" "$work"
bash "$here/run.sh" "$work" "$out" "$2" "$3"
bash "$here/recheck.sh" "$work" "$out" "$2" "$3"
python3 -B "$here/pairs.py" "$out" > "$out/pairs.tsv"
