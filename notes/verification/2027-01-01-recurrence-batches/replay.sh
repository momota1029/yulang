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
base=8cfc90b63c0931bf9f29a19aca6829134cb9a30c
first=70791a2817972a22c2b6fe9230a36930430495d5
second=be00c3241b06a68004c1a2da492c8518aec354cd
case "${4:-final}" in
    initial) implementation=$first ;;
    final) implementation=$second ;;
    *) exit 2 ;;
esac
git archive "$base" | tar xf - -C "$work/base-src"
git archive "$base" | tar xf - -C "$work/new-src"
git diff "$first^" "$implementation" -- crates/yu-core/src/effect/nominal/syntax/script/cps |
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
    if [[ $v == after || $v == normal ]]; then rm -r -- "$CARGO_TARGET_DIR"; fi
done
sed '/if build in ("before", "after"):/,+1d' "$here/../2027-01-01-helper-resume/permutations.py" |
    python3 -B - "$work"
python3 -B "$here/variants.py" "$work"
python3 -B "$here/ranges.py" "$work"
bash "$here/calls.sh" "$work" "$out"
rm -r -- "$work/before/target" "$work/latest/target"
bash "$here/run.sh" "$work" "$out" "$2" "$3"
python3 -B "$here/../2027-01-01-helper-resume/pairs.py" "$out" > "$out/pairs.tsv"
if [[ ${4:-final} == final ]]; then bash "$here/control.sh" "$work" "$out" "$2" "$3"; fi
