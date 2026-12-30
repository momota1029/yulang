#!/usr/bin/env bash
# Run at the repository root with an unused output path.
set -euo pipefail
ulimit -s 65536
export LC_ALL=C
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-8}
profile_cpu=${3:-10}
v2=${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}
src=${EVIDENCE:-$HOME/yulang-evidence-20261230}
dir=notes/verification/2026-12-30
lists=$dir-folded-lists
loops=$dir-loops-integration
readers=$dir-gather-streams
mean=$dir-weighted-mean
strings=$dir-document-positions
addresses=$dir-reused-subscripts
daily=$dir-everyday/daily.py
link=notes/verification/2026-12-29-word-counts/link.sh

for suite in "$lists" "$strings"; do
    sha256sum -c <(sed "s|  |  $src/|" "$suite/inputs.sha256")
done
for name in "$readers" "$mean" "$strings" "$addresses" "$loops"; do
    bash "$name/versions.sh" "$d/${name##*/}"
done
build() {
    local out=$1 code=$2 flags=${3:-syntax,pdf}
    CARGO_TARGET_DIR="$d/$out" cargo build --locked --release \
        --manifest-path "$d/${code#notes/verification/}/Cargo.toml" \
        -p yu-core --features "$flags" --lib --bin yuami
}
build before "$readers/base"
build columns "$readers/columns"
build indices "$addresses/indices"
build state "$mean/state"
build plural "$strings/plural"
build plain "$loops/combined"
build jit "$loops/combined" syntax,pdf,jit
before=$d/before/release
columns=$d/columns/release
indices=$d/indices/release
state=$d/state/release
plural=$d/plural/release
plain=$d/plain/release
jit=$d/jit/release

python3 -B "$readers/cases.py" "$d/edges"
python3 -B "$dir-short-reductions/cases.py" "$d/variants"
python3 -B "$addresses/extra.py" "$d/extra"
for v in before columns indices plain jit; do
    bash "$link" "$dir-indexed-sums/check.rs" "$d/$v/release" "$d/check-$v"
    for group in edges variants extra; do
        result="$d/$v-$group.tsv"
        "$d/check-$v" "$d/$group"/*.yu >"$result"
        if [[ $group == extra ]]; then
            cut -f1,7 "$result" | sha256sum | cmp - "$addresses/extra.sha256"
        else
            diff -u <(cut -f1,7 "$readers/$group.tsv") <(cut -f1,7 "$result")
        fi
    done
done
python3 -B "$mean/inputs.py" "$d/means"
python3 -B "$mean/compare.py" "$d/means" "$before/yuami" "$state/yuami" \
    "$plain/yuami" "$jit/yuami" >"$d/answers"
cmp "$d/answers" "$mean/all.txt"

compare_daily() {
    local label=$1 n=$2
    shift 2
    taskset -c "$cpu" python3 -B "$daily" "$v2" "$n" all "$@" >"$d/$label.csv"
    python3 -B "$daily" "$d/$label.csv" >"$d/$label.txt"
}
compare_daily gather 8 base="$before/yuami" plain="$columns/yuami"
compare_daily reuse 8 base="$columns/yuami" plain="$indices/yuami"
compare_daily combined 12 base="$before/yuami" plain="$plain/yuami" jit="$jit/yuami"
for pair in gather reuse; do
    if [[ $pair == gather ]]; then a=$before; b=$columns; else a=$columns; b=$indices; fi
    bash "$readers/profile.sh" "$src" "$v2/ev/life.yu" "$d/ir-$pair" "$a" "$b" "$profile_cpu"
done
for pair in single together; do
    if [[ $pair == single ]]; then a=$before; b=$state; c=$plural; else a=$plain; b=$jit; c=$jit; fi
    bash "$lists/series.sh" "$src" "$d/mean-$pair" "$a" "$b" "$cpu" "$pair"
    python3 -B "$lists/report.py" "$d/mean-$pair" "$d/mean-$pair"
    bash "$strings/measure.sh" "$src" "$d/text-$pair" "$a" "$c" "$cpu"
    python3 -B "$strings/report.py" "$d/text-$pair" "$d/text-$pair"
done
