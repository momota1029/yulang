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
private=$dir-tree-ownership
all=$dir-handler-and-tree-integration
daily=$dir-everyday/daily.py
link=notes/verification/2026-12-29-word-counts/link.sh
make_version() {
    local label=$1 folder=$2 script=$3
    bash "$script/versions.sh" "$d/src-$label"
    CARGO_TARGET_DIR="$d/$label" cargo build --locked --release \
        --manifest-path "$d/src-$label/$folder/Cargo.toml" \
        -p yu-core --features syntax,pdf --lib --bin yuami
}
make_version base combined "$prior"
make_version lowered lowered "$handler"
make_version spine spine "$tree"
make_version private private "$private"
make_version plain combined "$all"
CARGO_TARGET_DIR="$d/jit" cargo build --locked --release \
    --manifest-path "$d/src-plain/combined/Cargo.toml" \
    -p yu-core --features syntax,pdf,jit --lib --bin yuami

python3 -B "$prior/cases.py" "$d/cases"
for part in gcd handler spine; do
    case "$part" in
        gcd) script=$dir-everyday-instructions ;;
        handler) script=$handler ;;
        spine) script=$tree ;;
    esac
    python3 -B "$script/cases.py" "$d/$part-cases"
    for input in "$d/$part-cases"/*.yu; do
        ln -s "$input" "$d/cases/$part-${input##*/}"
    done
done
for name in base lowered spine private plain jit; do
    bin=$d/$name/release
    bash "$link" "$dir-indexed-sums/check.rs" "$bin" "$d/check-$name"
    case "$name" in
        lowered) subset=handler-cases; reference=$handler ;;
        spine|private) subset=spine-cases; reference=$tree ;;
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
spine=$d/spine/release
owned=$d/private/release
plain=$d/plain/release
jit=$d/jit/release
run_daily() {
    local key=$1
    shift
    taskset -c "$cpu" python3 -B "$daily" "$v2" 12 all base="$base/yuami" "$@" >"$d/$key.csv"
    python3 -B "$daily" "$d/$key.csv" >"$d/$key.txt"
}
run_daily errors plain="$d/lowered/release/yuami"
run_daily bst plain="$spine/yuami"
run_daily reuse spine="$spine/yuami" plain="$owned/yuami"
run_daily combined plain="$plain/yuami" jit="$jit/yuami"
inspect() {
    bash "$handler/inspect.sh" "$v2" "$src" "$d/$1" "$cpu" "$2" base="$3" after="$4"
}
inspect errors-cost errors "$base" "$d/lowered/release"
inspect spine-cost bst "$base" "$spine"
inspect private-cost bst "$spine" "$owned"
python3 -B "$private/sizes.py" "$v2" "$d/size"
for label in base after; do
    taskset -c "$cpu" "$d/private-cost/$label/count" "$d/size/"*.yu >"$d/sizes-$label.tsv"
done
