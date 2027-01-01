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
base=c076b261f6083455749d770fd3241cfb6045d6a6
first=d4f3d8cae7826b45740eddf676cf0acd2106a289
case "${4:-final}" in
    initial) impl=$first ;;
    short) impl=59f0361eccb02f1d8e775c4c97effdc01f8837bd ;;
    final) impl=84082ce94ca14798ce87c9c7ec08b2742d6b579e ;;
    *) exit 2 ;;
esac
prev=$here/../2027-01-01-recurrence-batches
git archive "$base" | tar xf - -C "$work/base-src"
git archive "$base" | tar xf - -C "$work/new-src"
git diff "$first^" "$impl" -- crates/yu-core/src/effect/nominal/syntax/script/cps |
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
    bash "$prev/check.sh" "$work" "$v"
    if [[ $v == after || $v == normal ]]; then rm -r -- "$CARGO_TARGET_DIR"; fi
done
bash "$here/check.sh" "$work" "$out"
timeout 300 bash "$here/timing.sh" "$work" "$out" "$2" "$3" "${4:-final}"
if [[ ${4:-final} != initial ]]; then
    timeout 30 taskset -c "$2" python3 -B "$here/sequence.py" "$work" >"$out/sequence.tsv"
fi
