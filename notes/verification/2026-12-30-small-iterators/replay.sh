#!/usr/bin/env bash
# Run at the repository root, with the two external program collections.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
trial=$here/../2026-12-30-architecture-trials
src=$(realpath "${EVIDENCE:-$HOME/yulang-evidence-20261230}")
v2=$(realpath "${V2:-$HOME/.cache/yuami-bench-2026-12-30/v2}")
daily=$here/../2026-12-30-everyday/daily.py
link=notes/verification/2026-12-29-word-counts/link.sh
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-6}
bash "$trial/inputs.sh" "$d/pre"
python3 -B "$here/rectangles.py" "$d/rect"
python3 -B "$here/variants.py" "$d/probe" inputs "$v2/ev/bfs.yu"
python3 -B "$here/warm.py" "$d/warm-src" inputs "$v2/ev"
python3 -B "$here/controls.py" "$d/control" inputs "$v2/ev"
printf 'input\tengine\tIr\n' >"$d/instructions.tsv"
mkdir "$d/strict"
for file in "$d/probe/"*.yu; do
    sed '/^use std::time::\*$/d' "$file" >"$d/strict/${file##*/}"
done

# Recreate just the runtime diff on the measured starting tree.
base=ad27293ce7
scalar=cedede363b
full=ae67b95eac
for tree in base scalar full; do
    mkdir "$d/$tree-src"
    git archive "$base" | tar xf - -C "$d/$tree-src"
done
for tree in scalar full; do
    git diff --binary "$scalar^" "${!tree}" -- crates/yu-core/src |
        git -C "$d/$tree-src" apply --no-index
done

declare -a clis runners
for label in base plain before jit scalar; do
    features=syntax,pdf
    case "$label" in
        base|before) tree=base ;;
        scalar) tree=scalar ;;
        plain|jit) tree=full ;;
    esac
    case "$label" in before|jit) features+=,jit ;; esac
    cargo build --locked --release --target-dir "$d/build-$label" \
        --manifest-path "$d/$tree-src/Cargo.toml" -p yu-core --features "$features" --lib --bin yuami
    bin=$d/build-$label/release
    (cd "$src" && LIB="$bin" BIN="$d" bash build.sh yuami "run-$label")
    clis+=("$label=$bin/yuami")
    runners+=("$label=$d/run-$label")
    if [[ "$label" != before ]]; then
        out=$d/verify-$label
        bash "$trial/validate.sh" "$d/pre/all" "$out" "$label=$bin"
        "$out/check-$label" "$d/strict/"*.yu >"$d/probe-$label.tsv"
        "$out/depth-$label" "$d/strict/"*.yu >"$d/depth-$label.tsv"
        cmp <(cut -f1,7 "$d/probe-base.tsv") <(cut -f1,7 "$d/probe-$label.tsv")
        cmp "$d/depth-base.tsv" "$d/depth-$label.tsv"
        "$out/check-$label" "$d/rect/"*.yu >"$d/rect-$label.tsv"
        python3 -B "$here/rectangles.py" "$d/rect" "$d/rect-$label.tsv"
        "$out/depth-$label" "$d/rect/"*.yu >"$d/rect-depth-$label.tsv"
        cmp "$d/rect-depth-base.tsv" "$d/rect-depth-$label.tsv"
        bash "$link" "$here/../2026-12-30-reuse-integers/count.rs" "$bin" "$d/$label-alloc"
        "$d/$label-alloc" "$d/probe/"*.yu >"$d/$label-alloc.tsv"
    fi
    if [[ "$features" == syntax,pdf ]]; then
        bash "$link" "$trial/count.rs" "$bin" "$d/$label-count"
        for input in bfs bytes bank; do
            folder=control
            if [[ "$input" == bfs ]]; then folder=probe; fi
            file=$d/$label-$input
            valgrind --quiet --tool=callgrind --callgrind-out-file="$file.cg" \
                "$d/$label-count" "$d/$folder/$input.yu"
            callgrind_annotate --auto=no --inclusive=yes --tree=calling --threshold=99 \
                "$file.cg" >"$file.ir"
            awk -v input="$input" -v tag="$label" '/ \* .*:count::measured/ {
                gsub(",","",$1)
                print input"\t"tag"\t"$1
            }' "$file.ir" >>"$d/instructions.tsv"
        done
    fi
done

compare() {
    local label=$1 script=$2
    shift 2
    taskset -c "$cpu" python3 -B "$script" "$@" >"$d/$label.csv"
    python3 -B "$script" "$d/$label.csv" >"$d/$label.txt"
}
compare variants "$here/variants.py" "$d/probe" "${runners[@]}"
rustc --edition 2024 -O "$here/maze.rs" -o "$d/warm-src/maze"
compare warm "$here/warm.py" "$d/warm-src" "${clis[@]}"
compare daily "$daily" "$v2" 8 all "${clis[@]}"
compare repeat "$daily" "$v2" 16 bank,bytes,harmonic,evaltree,mods,bfs "${clis[@]:0:4}"
compare controls "$here/controls.py" "$d/control" "${runners[@]}"
