#!/usr/bin/env bash
# Run at the repository root with a fresh scratch directory.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
previous=$here/../2026-12-30-ssa
mkdir "${1:?new directory}"
d=$(realpath "$1")
cpu=${2:-6}
bash "$here/../2026-12-30-architecture-trials/inputs.sh" "$d/pre"
python3 -B "$previous/cases.py" "$d/previous"
python3 -B "$previous/edges.py" "$d/cuts"
python3 -B "$here/cases.py" "$d/edges" edges
python3 -B "$here/cases.py" "$d/timed" timed
mkdir "$d/control"
for tag in mixed_65536 branch_65536 computed_65536; do
    cp "$d/previous/$tag".{yu,out} "$d/control/"
done

base=539b6680d4
pilot=6f0a0f3b2a
tuned=089e9d6d45
impl=c3341141c1
for tree in base pilot tuned new; do
    mkdir "$d/$tree"
    git archive "$base" | tar xf - -C "$d/$tree"
done
git diff --binary "$pilot^" "$pilot" -- crates/yu-core/src | git -C "$d/pilot" apply --no-index
git diff --binary "$pilot^" "$tuned" -- crates/yu-core/src | git -C "$d/tuned" apply --no-index
git diff --binary "$pilot^" "$impl" -- crates/yu-core/src | git -C "$d/new" apply --no-index

for label in base scalar before pilot tuned plain jit; do
    features=syntax,pdf,ssa
    case "$label" in
        base|before) tree=base ;;
        pilot|scalar) tree=pilot ;;
        tuned) tree=tuned ;;
        plain|jit) tree=new ;;
    esac
    case "$label" in before|pilot|tuned|jit) features+=,jit ;; esac
    cargo build --release --locked --target-dir "$d/build-$label" \
        --manifest-path "$d/$tree/Cargo.toml" -p yu-core --features "$features" --lib --bin yuami
    bin=$d/build-$label/release
    bash "$here/link-check.sh" "$d" "$label" "$bin"
    if [[ $label != before ]]; then bash "$here/validate.sh" "$d" "$label" "$bin"; fi
    if [[ $label == plain || $label == jit || $label == scalar || $label == tuned ]]; then
        bash "$previous/link.sh" "$bin" "$d/hot-$label" --cfg trial --cfg long
    fi
done
mkdir "$d/probe"
for name in first_65536_{0,127,128,32768}_0 reply_65536_257; do
    cp "$d/timed/$name".{yu,out} "$d/probe/"
done
taskset -c "$cpu" python3 -B "$previous/compare.py" "$d/probe" 4 \
    before="$d/bench-before" jit="$d/bench-pilot" >"$d/probe.csv"
python3 -B "$previous/compare.py" "$d/probe.csv" >"$d/probe.txt"
compare() {
    local name=$1 source=$2 rounds=$3
    shift 3
    taskset -c "$cpu" python3 -B "$previous/compare.py" "$d/$source" "$rounds" "$@" >"$d/$name.csv"
    python3 -B "$previous/compare.py" "$d/$name.csv" >"$d/$name.txt"
}
for tag in timed control; do
    compare "first-$tag" "$tag" 6 base="$d/bench-base" plain="$d/bench-scalar" \
        before="$d/bench-before" pilot="$d/bench-pilot" jit="$d/bench-tuned"
done
taskset -c "$cpu" python3 -B "$here/hot.py" "$d" scalar tuned >"$d/first-hot.csv"
python3 -B "$here/hot.py" "$d/first-hot.csv" >"$d/first-hot.txt"
compare retest control 10 plain="$d/bench-scalar" base="$d/bench-base"

for tag in timed control; do
    compare "$tag" "$tag" 6 base="$d/bench-base" scalar="$d/bench-scalar" plain="$d/bench-plain" \
        before="$d/bench-before" tuned="$d/bench-tuned" jit="$d/bench-jit"
done
taskset -c "$cpu" python3 -B "$here/hot.py" "$d" >"$d/hot.csv"
python3 -B "$here/hot.py" "$d/hot.csv" >"$d/hot.txt"
compare jit-check control 12 jit="$d/bench-jit" tuned="$d/bench-tuned" before="$d/bench-before"
