#!/usr/bin/env bash
# Run at the Git root on native x86-64 Linux. Use a new output directory.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off PYTHONDONTWRITEBYTECODE=1
here=$(realpath "$(dirname "$0")")
mkdir "$1"
out=$(realpath "$1")
df -h "$out"
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
a=$2
b=$3
bash "$here/prepare.sh" "$d"
if [[ ${4:-all} == inputs ]]; then mv "$d/inputs" "$out/inputs"; exit 0; fi
mkdir -p "$out/address" "$out/timing"
for v in before after latest normal; do
    r=$d/$v
    revision=89af90b238209a4110975e5a8e393094cdb0f908
    case $v in
        before) revision=896d4d335e017c329819fc1d0911dfdd1d0ed494 ;;
        after) revision=582cd96b66672a61a7537051721e847d4a151916 ;;
    esac
    mkdir "$r/src"
    git archive "$revision" | tar xf - -C "$r/src"
    cp scripts/release/build-ordered.py "$r/src/scripts/release/"
    export CARGO_TARGET_DIR=$r/target
    bin=$CARGO_TARGET_DIR/release
    unset YUAMI_STANDARD_HEADERS
    flags=(--jit)
    if [[ $v == normal ]]; then
        export YUAMI_STANDARD_HEADERS=$r/standard.headers
        flags=()
        (cd "$r/src" && bash scripts/release/build-checked.sh --lib)
    else
        (cd "$r/src" && cargo build --locked --release -p yu-core --features syntax,pdf,jit --lib --bin yuami)
    fi
    bash "$here/link.sh" "$r" base both
    if [[ $v == before || $v == after ]]; then continue; fi
    cp "$bin/yuami" "$r/yuami"
    (cd "$r/src" && python3 -B scripts/release/build-ordered.py "${flags[@]}" \
        "$d/inputs/cases/init.yu" "$d/inputs/paths/border.yu") >"$r/exe"
    cp "$(cat "$r/exe")" "$r/yuami-helper"
    bash "$here/driver.sh" "$r"
    mode=jit
    if [[ $v == normal ]]; then mode=plain; fi
    bash "$here/footprint.sh" "$d" "$v" helper "$a" >"$out/address/cli-$mode.tsv"
done
python3 -B "$here/verify.py" "$d" >"$out/check.tsv"
bash "$here/match.sh" "$d" "$out/address" "$a"
measure_pair() { bash "$here/pair.sh" "$d" "$out/timing/$1" "${@:2}"; }
measure_pair rebuild "$a" before/base after/base first cold main
measure_pair base-10 "$b" before/base after/base first cold main
for n in 6 10; do
    cpu=$a
    if [[ $n == 10 ]]; then cpu=$b; fi
    measure_pair "pin-$n" "$cpu" before/pin after/pin first cold main
    measure_pair "split-$n" "$cpu" before/split after/split first direct
    for mode in plain jit; do
        group=cli-order-$mode-$n
        v=normal
        if [[ $mode == jit ]]; then v=latest; fi
        if [[ $mode == plain || $n == 10 ]]; then
            bash "$here/cli.sh" "$d" "$out/timing/$group" "$cpu" "$v" helper
        fi
        measure_pair "$group" "$cpu" "$v/base" "$v/full" first cold main paths warm daily
    done
done
python3 -B "$here/results.py" "$out" >"$out/results.tsv"
