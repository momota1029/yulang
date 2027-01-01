#!/usr/bin/env bash
# Run from the checkout root with a new output directory and two logical CPUs.
set -euo pipefail
ulimit -s 65536
ulimit -c 0
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
unset YUAMI_STANDARD_HEADERS
here=$(realpath "$(dirname "$0")")
mkdir "$1"
out=$(realpath "$1")
df -h "$out"
work=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/base-src" "$work/new-src"
base=38e16cb47e92f59f5ef662833892d502b9264900
first=2313920b221c04ddc2632f359c4f3a2246d99566
case "${4:-final}" in
    initial) implementation=$first ;;
    final) implementation=5f295ed5454ceb8b7d452ae242ab42dd7e44873c ;;
    *) exit 2 ;;
esac
prev=$here/../2027-01-01-recurrence-batches
git archive "$base" | tar xf - -C "$work/base-src"
git archive "$base" | tar xf - -C "$work/new-src"
git diff "$first^" "$implementation" -- crates/yu-core/src/effect/nominal/syntax/script/cps |
    git -C "$work/new-src" apply -
bash "$prev/check.sh" "$work" prepare
python3 -B "$here/inputs.py" "$work"
python3 -B "$here/other/fib.py" --oracle "$work/large/digits1000000.out"
for v in before after latest normal; do
    features=syntax,pdf
    if [[ $v == before || $v == latest ]]; then features+=,jit; fi
    src=$work/base-src
    if [[ $v == latest || $v == normal ]]; then src=$work/new-src; fi
    export CARGO_TARGET_DIR="$work/$v/target"
    (cd "$src" && cargo build --release --locked -j6 -p yu-core --features "$features" --lib --bin yuami)
    cp "$CARGO_TARGET_DIR/release/yuami" "$work/$v/yuami"
    bash "$prev/check.sh" "$work" "$v"
    if [[ $v == after || $v == normal ]]; then rm -r -- "$CARGO_TARGET_DIR"; fi
done
bash "$here/check.sh" "$work" "$out"
timeout 600 bash "$here/timing.sh" "$work" "$out" "$2" "$3"
