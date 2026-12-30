#!/usr/bin/env bash
# Run from the repository root with an unused destination directory.
set -euo pipefail
export LC_ALL=C
ulimit -s 65536
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-8}
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
dir=notes/verification/2026-12-30
prior=$dir-everyday-integration
handler=$dir-local-failures
tree=$dir-tree-spines
old=$dir-handler-and-tree-integration
wide=$dir-integer-accumulators
sum=$dir-coprime-sums
account=$dir-range-structure-updates
all=$dir-number-and-slot-integration
daily=$dir-everyday/daily.py
link=notes/verification/2026-12-29-word-counts/link.sh
make_version() {
    local label=$1 folder=$2 script=$3
    bash "$script/versions.sh" "$d/src-$label"
    CARGO_TARGET_DIR="$d/$label" cargo build --locked --release \
        --manifest-path "$d/src-$label/$folder/Cargo.toml" \
        -p yu-core --features syntax,pdf --lib --bin yuami
}
make_version base combined "$old"
make_version wide wide "$wide"
make_version sum sums "$sum"
make_version account rows "$account"
make_version plain combined "$all"
CARGO_TARGET_DIR="$d/jit" cargo build --locked --release \
    --manifest-path "$d/src-plain/combined/Cargo.toml" \
    -p yu-core --features syntax,pdf,jit --lib --bin yuami

python3 -B "$prior/cases.py" "$d/cases"
for part in gcd handler spine wide sum account; do
    case "$part" in
        gcd) script=$dir-everyday-instructions ;;
        handler) script=$handler ;;
        spine) script=$tree ;;
        wide) script=$wide ;;
        sum) script=$sum ;;
        account) script=$account ;;
    esac
    python3 -B "$script/cases.py" "$d/$part-cases"
    for input in "$d/$part-cases"/*.yu; do
        ln -s "$input" "$d/cases/$part-${input##*/}"
    done
done
for name in base wide sum account plain jit; do
    bin=$d/$name/release
    bash "$link" "$dir-indexed-sums/check.rs" "$bin" "$d/check-$name"
    case "$name" in
        wide) subset=wide-cases; reference=$wide ;;
        sum) subset=sum-cases; reference=$sum ;;
        account) subset=account-cases; reference=$account ;;
        *) subset=cases; reference=$all ;;
    esac
    "$d/check-$name" "$d/$subset"/*.yu >"$d/$name.tsv"
    diff -u <(cut -f1,7 "$reference/before.tsv") <(cut -f1,7 "$d/$name.tsv")
    if [[ $subset == cases ]]; then
        bash "$link" "$prior/depth.rs" "$bin" "$d/depth-$name"
        "$d/depth-$name" "$d"/cases/*.yu >"$d/depth-$name.tsv"
        sha256sum "$d/depth-$name.tsv" | cut -d' ' -f1 | cmp - "$all/depth.sha256"
    fi
done
base=$d/base/release
plain=$d/plain/release
jit=$d/jit/release
run_daily() {
    local key=$1
    shift
    taskset -c "$cpu" python3 -B "$daily" "$v2" 12 all base="$base/yuami" "$@" >"$d/$key.csv"
    python3 -B "$daily" "$d/$key.csv" >"$d/$key.txt"
}
for label in wide sum account; do
    run_daily "$label" plain="$d/$label/release/yuami"
done
run_daily combined plain="$plain/yuami" jit="$jit/yuami"
python3 -B "$old/comparison.py" "$d/combined.csv"
taskset -c "${3:-4}" python3 -B "$daily" "$v2" 24 all jit="$jit/yuami" base="$base/yuami" plain="$plain/yuami" >"$d/repeat.csv"
python3 -B "$daily" "$d/repeat.csv" >"$d/repeat.txt"
python3 -B "$old/comparison.py" "$d/repeat.csv"
python3 -B "$wide/exact.py" "$d/integers" "$base/yuami" "$d/wide/release/yuami" "$plain/yuami" "$jit/yuami"
for name in base plain jit; do
    sed -n '1p; /^sum-/s/^sum-//p' "$d/$name.tsv" >"$d/$name-rat.tsv"
done
python3 -B "$sum/verify.py" "$d/sum-cases" "$d/sum.tsv" "$d/"*-rat.tsv
inspect() {
    bash "$1/inspect.sh" "$v2" "$src" "$d/$2-cost" "$cpu" "$2" base="$base" after="$d/$3/release"
}
inspect "$handler" bigint wide
inspect "$sum" harmonic sum
inspect "$handler" bank account
