#!/usr/bin/env bash
# Run at the repository root. Use a new output directory.
set -euo pipefail
export LC_ALL=C
ulimit -s 65536
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-8}
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
dir=notes/verification/2026-12-30
calls=$dir-everyday-instructions
text=$dir-appending-text
disks=$dir-physics-imports
steps=$dir-producer-folds
trees=$dir-fixed-tree-reductions
send=$dir-sent-ranges
arrays=$dir-global-loop-columns
all=$dir-everyday-integration
daily=$dir-everyday/daily.py
link=notes/verification/2026-12-29-word-counts/link.sh
sha256sum -c <(sed "s|  |  $src/|" "$arrays/inputs.sha256")
make_version() {
    local name=$1 version=$2 script=$3
    bash "$script/versions.sh" "$d/src-$name"
    CARGO_TARGET_DIR="$d/$name" cargo build --locked --release \
        --manifest-path "$d/src-$name/$version/Cargo.toml" \
        -p yu-core --features syntax,pdf --lib --bin yuami
}
make_version base combined "$dir-loops-integration"
make_version plural plural "$dir-document-positions"
make_version calls calls "$calls"
make_version text owned "$text"
make_version order order "$disks"
make_version integer integer "$steps"
make_version trees plan "$trees"
make_version send forward "$send"
make_version globals globals "$arrays"
make_version plain combined "$all"
CARGO_TARGET_DIR="$d/jit" cargo build --locked --release \
    --manifest-path "$d/src-plain/combined/Cargo.toml" \
    -p yu-core --features syntax,pdf,jit --lib --bin yuami
python3 -B "$all/cases.py" "$d/cases"
python3 -B "$calls/cases.py" "$d/edges"
for input in "$d"/edges/*.yu; do
    ln -s "$input" "$d/cases/gcd-${input##*/}"
done
for name in base calls send plain jit; do
    bin=$d/$name/release
    bash "$link" "$dir-indexed-sums/check.rs" "$bin" "$d/check-$name"
    if [[ $name == calls ]]; then
        "$d/check-$name" "$d"/edges/*.yu >"$d/calls.tsv"
        diff -u <(cut -f1,7 "$calls/paths.tsv") <(cut -f1,7 "$d/calls.tsv")
        continue
    fi
    "$d/check-$name" "$d"/cases/*.yu >"$d/$name.tsv"
    diff -u <(cut -f1,7 "$all/before.tsv") <(cut -f1,7 "$d/$name.tsv")
    bash "$link" "$all/depth.rs" "$bin" "$d/depth-$name"
    "$d/depth-$name" "$d"/cases/*.yu >"$d/depth-$name.tsv"
    sha256sum "$d/depth-$name.tsv" | cut -d' ' -f1 | cmp - "$all/depth.sha256"
done

compare_daily() {
    local label=$1 n=$2 cases=$3
    shift 3
    taskset -c "$cpu" python3 -B "$daily" "$v2" "$n" "$cases" "$@" >"$d/$label.csv"
    python3 -B "$daily" "$d/$label.csv" >"$d/$label.txt"
}
base=$d/base/release
plural=$d/plural/release
plain=$d/plain/release
jit=$d/jit/release
compare_daily recursion 10 all base="$base/yuami" plain="$d/calls/release/yuami"
compare_daily append 8 all base="$plural/yuami" after="$d/text/release/yuami"
compare_daily physics 12 physics base="$base/yuami" plain="$d/order/release/yuami"
compare_daily response 10 all base="$base/yuami" plain="$d/integer/release/yuami"
compare_daily tree 10 all base="$d/calls/release/yuami" plain="$d/trees/release/yuami"
compare_daily generator 10 all before="$d/integer/release/yuami" plain="$d/send/release/yuami"
compare_daily combined 12 all base="$base/yuami" plain="$plain/yuami" jit="$jit/yuami"
bash "$text/sizes.sh" "$v2" "$d/sizes" "$plural" "$d/text/release" "$cpu"
bash "$text/count.sh" "$d/sizes" "$d/counts" "$plural" "$d/text/release"
python3 -B "$disks/check.py" "$d/check-disks" "$base/yuami" "$d/order/release/yuami" \
    "$plain/yuami" "$jit/yuami" >"$d/disks.txt"
cmp "$d/disks.txt" "$disks/all.txt"
taskset -c "$cpu" python3 -B "$disks/compare.py" "$v2" "$d/external" \
    base="$base/yuami" order="$d/order/release/yuami"

for side in pair combined; do
    if [[ $side == pair ]]; then a=$base; b=$d/globals/release; else a=$plain; b=$jit; fi
    bash "$arrays/measure.sh" "$src" "$d/algorithms-$side" "$a" "$b" "$cpu"
    python3 -B "$arrays/report.py" "$d/algorithms-$side" "$d/algorithms-$side"
done
if [[ ${PROFILE:-0} == 1 ]]; then
    for name in plural text; do
        lib=$d/$name/release
        (cd "$d/algorithms-pair" && LIB="$lib" BIN="$d" bash build.sh yuami "run-$name")
    done
    bash "$calls/profile.sh" "$v2" "$d/run-plural" "$d/ir" "$cpu" gcd gen errors bst evaltree concat physics
    bash "$calls/profile.sh" "$v2" "$d/run-text" "$d/append-ir" "$cpu" concat
fi
