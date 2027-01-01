#!/usr/bin/env bash
# From the repository root on Linux. Write evidence to standard output.
set -euo pipefail
D=notes/verification/2027-01-01-inference-reuse
M=notes/verification/2026-12-31-main-inference
base=64f279604f82a7f81ec1f69497aac1e8093f54ab
final=${AFTER:-be66c1df9d71f82acf595d1fcf61eaec5d991666}
cpu=${CPU:-10}
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-reuse.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$P/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
python3 -B "$M/programs.py" "$P/inputs"
python3 -B "$D/prepare.py" "$P"
python3 -B "$D/allocation.py" "$P"
mkdir "$P/reports"
bash "$D/generate.sh" "$P/reports"
cp "$P/bench/compare.py" "$M/probe.rs" "$P/reports/"
for side in control final; do
    rev=$base
    if [[ $side == final ]]; then rev=$final; fi
    tree="$P/src-$side"
    mkdir "$tree"
    # The published branch can carry the identical changes on a later
    # parser base. Apply those changes to the original measurement base.
    if git cat-file -e "$rev^{commit}" 2>/dev/null; then
        git archive --format=tar "$rev" | tar -xf - -C "$tree"
    else
        case "$rev" in
            e4eb309ad3120c8bd52a3f074d3d928321626818) mapped=05f384ec3a74dbf4c47f2bdd96ba67161b8be6cc ;;
            be66c1df9d71f82acf595d1fcf61eaec5d991666) mapped=df45da7dc7085f19de1ad6c75be4d287920eff35 ;;
            *) echo "Unknown commit $rev" >&2; exit 1 ;;
        esac
        git archive --format=tar "$base" | tar -xf - -C "$tree"
        git diff --binary 9b69aad6776b124046400623e700f17730c4ac3d "$mapped" | (cd "$tree" && git apply --no-index -)
    fi
    (cd "$tree" && CARGO_TARGET_DIR="$P/build-$side" cargo build -j 7 --locked --release -p yu-core --lib --features syntax)
    for dir in bench alloc reports; do
        python3 -B "$P/$dir/compare.py" --link "$P/build-$side/release" "$P/$dir/$side"
    done
    timeout 45s "$P/bench/$side" --public > "$P/$side.public"
    timeout 180s bash "$D/check.sh" "$P/reports" "$side"
done
cmp "$P/control.public" "$P/final.public"
bash "$D/verify.sh" "$P/reports"
time timeout 125s taskset -c "$cpu" "$P/bench/control" --pair "$P/bench/final" > "$P/final.jsonl"
cat "$P/final.jsonl"
python3 -B "$D/summary.py" "$P/final.jsonl"
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for name in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
    files+=("$P/inputs/$name.yu")
done
[[ ${#files[@]} == 43 ]]
for side in control final; do
    time timeout 60s taskset -c "$cpu" "$P/alloc/$side" "${files[@]}" "${files[@]:0:3}" \
        "$P"/inputs/{small,wide,weak,fields}.yu > "$P/$side.csv"
    echo "$side"
    cat "$P/$side.csv"
done
