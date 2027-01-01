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
base=21786e3d70810bd1edc029b71cfb5cacea60b6a8
first=141dde79cdfd8f119367498a0ec96b05e26252dd
case "${4:-final}" in
    initial) impl=$first ;;
    final) impl=25abe41a8ca8b061ec89b63401f1a9f3aea4616f ;;
    *) exit 2 ;;
esac
prev=$here/../2027-01-01-recurrence-batches
git archive "$base" | tar xf - -C "$work/base-src"
git archive "$base" | tar xf - -C "$work/new-src"
git diff "$first^" "$impl" -- crates/yu-core/src/effect/nominal/syntax/script/cps |
    git -C "$work/new-src" apply -
bash "$here/check.sh" "$work" prepare "${4:-final}"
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
bash "$here/check.sh" "$work" "$out" "${4:-final}"
timeout 300 bash "$here/timing.sh" "$work" "$out" "$2" "$3" "${4:-final}"
