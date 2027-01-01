#!/usr/bin/env bash
# From the repository root on native Linux x86_64, with the public revisions in Git.
set -euo pipefail
N=notes/verification
M=$N/2026-12-31-main-inference
R=$N/2027-01-01-inference-reuse
D=$N/2027-01-01-inference-cold
Z=$N/2027-01-01-inference-entry
control=602fdfc4890ad5b59e8fb05200d11f98e3bc6e80
final=8c3354c55434c09084d6807021f7eced30e8fc18
compact=386ace353322e19f36da07f7f4ccb1aa14d436a4
cpu=${CPU:-10}
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-entry.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
unset YUAMI_STANDARD_HEADERS
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1 YUAMI_WORKLOAD="$P/inputs"
export RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
python3 -B "$M/programs.py" "$P/inputs"
python3 -B "$R/prepare.py" "$P"
python3 -B "$R/allocation.py" "$P"
python3 -B "$Z/cold.py" "$P"
mkdir "$P/reports" "$P/annotations"
cp "$Z/nested.yu" "$P/annotations/"
bash "$R/generate.sh" "$P/reports"
cp "$P/bench/compare.py" "$M/probe.rs" "$P/reports/"
for part in cursors sites operands; do
    python3 -B "$N/2027-01-01-inference-$part/cases.py" "$P/$part"
done
source "$D/paths.sh"
for side in control final; do
    if [[ $side == final ]]; then
        python3 -B "$D/five.py" "$P"
        python3 -B "$Z/prepair.py" "$P"
    fi
    mkdir "$P/src"
    bash "$R/archive.sh" "${!side}" | tar -xf - -C "$P/src"
    (cd "$P/src" && CARGO_TARGET_DIR="$P/build" cargo build -j7 --locked --release -p yu-core --lib --features syntax)
    for dir in bench alloc reports; do
        python3 -B "$P/$dir/compare.py" --link "$P/build/release" "$P/$dir/$side"
    done
    rm -r -- "$P/src" "$P/build"
    if [[ $side == control && ${PROFILE:-0} == 1 ]]; then
        time printf '%s 1\n' 24 25 26 | timeout 65s taskset -c "$cpu" perf record -F 1801 -e task-clock:u --all-user -o "$P/control.data" -- "$P/bench/control"
        perf report -i "$P/control.data" --stdio --percent-limit 0.35 -s symbol --no-children
    fi
    time timeout 65s taskset -c "$cpu" "$P/alloc/$side" "${files[@]}" "$P/inputs/weak.yu" > "$P/$side.csv"
    cat "$P/$side.csv"
    if [[ $side == final ]]; then
        time timeout 270s taskset -c "$cpu" "$P/bench/final" --pair "$P/bench/control" > "$P/pairs"
        test "$(wc -l < "$P/pairs")" = 360
        head -36 "$P/pairs" > "$P/first.jsonl"
        tail -n +37 "$P/pairs" > "$P/final.jsonl"
        cat "$P/pairs"
        python3 -B "$R/summary.py" "$P/final.jsonl"
    fi
    for part in cursors sites operands annotations; do
        timeout 85s "$P/reports/$side" --report "$P"/"$part"/*.yu > "$P/$side.$part"
        cmp "$P/control.$part" "$P/$side.$part"
    done
    timeout 95s "$P/bench/$side" --public > "$P/$side.public"
    cmp "$P/control.public" "$P/$side.public"
    timeout 300s bash "$R/check.sh" "$P/reports" "$side"
done
bash "$R/verify.sh" "$P/reports"
for part in cursors sites operands annotations; do
    python3 -B "$M/compare_reports.py" "$P/control.$part" "$P/final.$part"
done
# The last change only rechecks how registration sites are encoded.
mkdir "$P/src"
bash "$R/archive.sh" "$compact" | tar -xf - -C "$P/src"
(cd "$P/src" && CARGO_TARGET_DIR="$P/build" cargo build -j5 --locked --release -p yu-core --lib --features syntax)
python3 -B "$P/alloc/compare.py" --link "$P/build/release" "$P/alloc/compact"
rm -r -- "$P/src" "$P/build"
time timeout 65s taskset -c "$cpu" "$P/alloc/compact" "${files[@]}" "$P/inputs/weak.yu" > "$P/compact.csv"
cat "$P/compact.csv"
python3 -B "$Z/stats.py" "$P"
