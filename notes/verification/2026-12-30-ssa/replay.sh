#!/usr/bin/env bash
# Run from the repo root. V2 points to the external ev and lv workloads.
set -euo pipefail
export YULANG_CACHE=off YUAMI_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
trial=$here/../2026-12-30-architecture-trials
daily=$here/../2026-12-30-everyday/daily.py
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-6}

bash "$trial/inputs.sh" "$d/pre"
python3 -B "$here/cases.py" "$d/selected"
python3 -B "$here/edges.py" "$d/cuts"
base=a5b95e39a8
impl=ca0a656955
for tree in base final; do
    mkdir "$d/$tree"
    git archive "$base" | tar xf - -C "$d/$tree"
done
git diff --binary "$impl^" "$impl" -- crates/yu-core/src crates/yu-core/Cargo.toml |
    git -C "$d/final" apply --no-index

declare -a runners clis
for label in base plain before jit; do
    features=syntax,pdf
    extra=()
    case "$label" in
        base|before) tree=base ;;
        plain|jit) tree=final; features+=,ssa; extra=(--cfg trial) ;;
    esac
    case "$label" in before|jit) features+=,jit ;; esac
    cargo build --release --locked --target-dir "$d/build-$label" \
        --manifest-path "$d/$tree/Cargo.toml" -p yu-core --features "$features" --lib --bin yuami
    bin=$d/build-$label/release
    bash "$here/link.sh" "$bin" "$d/bench-$label" "${extra[@]}"
    runners+=("$label=$d/bench-$label")
    clis+=("$label=$bin/yuami")
    if [[ $label != before ]]; then
        out=$d/verify-$label
        bash "$trial/validate.sh" "$d/pre/all" "$out" "$label=$bin"
        "$out/check-$label" "$d/selected/"*_{32,2048}.yu >"$d/new-$label.tsv"
        cmp <(cut -f1,7 "$d/new-base.tsv") <(cut -f1,7 "$d/new-$label.tsv")
        "$out/depth-$label" "$d/selected/"*_{32,2048}.yu >"$d/new-depth-$label.tsv"
        cmp "$d/new-depth-base.tsv" "$d/new-depth-$label.tsv"
        "$out/check-$label" "$d/cuts/"*.yu >"$d/cut-$label.tsv"
        python3 -B "$here/edges.py" "$d/cuts" "$d/cut-$label.tsv"
        "$out/depth-$label" "$d/cuts/"*.yu >"$d/cut-depth-$label.tsv"
        cmp "$d/cut-depth-base.tsv" "$d/cut-depth-$label.tsv"
    fi
done
taskset -c "$cpu" python3 -B "$here/compare.py" "$d/selected" 6 "${runners[@]}" >"$d/paired.csv"
python3 -B "$here/compare.py" "$d/paired.csv" >"$d/paired.txt"
taskset -c "$cpu" python3 -B "$here/rivals-run.py" "$d/selected" 6 >"$d/rivals.csv"
python3 -B "$here/rivals-run.py" "$d/rivals.csv" >"$d/rivals.txt"
if [[ -d "$v2/ev" && -d "$v2/lv" ]]; then
    taskset -c "$cpu" python3 -B "$daily" "$v2" 6 all "${clis[@]}" >"$d/daily.csv"
    python3 -B "$daily" "$d/daily.csv" >"$d/daily.txt"
fi
bash "$here/link.sh" "$d/build-jit/release" "$d/hot" --cfg trial --cfg long
taskset -c "$cpu" python3 -B "$here/sustained.py" "$d/selected" "$d/hot" >"$d/sustained.csv"
python3 -B "$here/sustained.py" "$d/sustained.csv" >"$d/sustained.txt"
for label in base jit; do
    "$d/verify-$label/depth-$label" "$d/selected/"*_65536.yu >"$d/big-depth-$label.tsv"
done
cmp "$d/big-depth-base.tsv" "$d/big-depth-jit.tsv"
if [[ -d "$v2/ev" && -e "$d/daily.csv" ]]; then
    link=notes/verification/2026-12-29-word-counts/link.sh
    python3 -B "$here/controls.py" "$d/control" inputs "$v2/ev"
    for label in plain jit; do
        bash "$link" "$here/coverage.rs" "$d/build-$label/release" "$d/coverage-$label"
        "$d/coverage-$label" "$v2/ev/"{bank,bfs,bigint,bst,bytes,concat,errors,evaltree,gcd,gen,harmonic,knapsack,life,log,physics,route,wordcount}.yu >"$d/coverage-$label.tsv"
    done
    cmp "$d/coverage-plain.tsv" "$d/coverage-jit.tsv"
    src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
    if [[ -e "$src/yuami.rs" ]]; then
        declare -a checks
        for label in base plain before jit; do
            (cd "$src" && LIB="$d/build-$label/release" BIN="$d" bash build.sh yuami "run-$label")
            checks+=("$label=$d/run-$label")
        done
        taskset -c "$cpu" python3 -B "$here/controls.py" "$d/control" "$d/daily.csv" "${checks[@]}" >"$d/controls.csv"
        python3 -B "$here/controls.py" "$d/controls.csv" >"$d/controls.txt"
    fi
    bash "$here/instructions.sh" "$d" base="$d/build-base/release" plain="$d/build-plain/release" \
        before="$d/build-before/release" jit="$d/build-jit/release"
fi
