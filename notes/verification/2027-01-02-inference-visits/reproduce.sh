#!/usr/bin/env bash
# Run from the repository root on Linux x86_64.
set -euo pipefail
N=notes/verification
M=$N/2026-12-31-main-inference
R=$N/2027-01-01-inference-reuse
D=$N/2027-01-01-inference-cold
Z=$N/2027-01-01-inference-entry
W=$N/2027-01-02-inference-fresh
V=$N/2027-01-02-inference-visits
cpu=${CPU:-10}
timing_cpu=${TIMING_CPU:-15}
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-visits.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
unset YUAMI_STANDARD_HEADERS
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1 YUAMI_WORKLOAD="$P/inputs"
export RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8 CARGO_TARGET_DIR="$P/build" CARGO_BUILD_JOBS=8
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
ulimit -s 32768
python3 -B "$M/programs.py" "$P/inputs"
python3 -B "$R/prepare.py" "$P"
python3 -B "$R/allocation.py" "$P"
python3 -B "$Z/cold.py" "$P"
mkdir "$P/reports" "$P/annotations" "$P/profile"
cp "$Z/nested.yu" "$P/annotations/"
bash "$R/generate.sh" "$P/reports"
cp "$P/bench/compare.py" "$M/probe.rs" "$P/reports/"
cp "$P/bench/compare.py" "$P/profile/"
for part in cursors sites operands; do
    python3 -B "$N/2027-01-01-inference-$part/cases.py" "$P/$part"
done
source "$D/paths.sh"
python3 -B "$W/measure-prep.py" "$P"
python3 -B "$V/expressions.py" "$P/expressions"
cp "$V/sample.rs" "$P/profile/probe.rs"
sed 's/(side + "-fresh")/side/' "$W/time.py" > "$P/time.py"
build() {
    local side=$1 dir file="$P/src/crates/yu-core/src/effect/nominal/syntax/prelude.rs"
    mkdir "$P/src"
    bash "$V/archive.sh" "$side" | tar -xf - -C "$P/src"
    sed -i 's/pub(super) fn load_standard()/pub fn load_standard()/' "$file"
    grep -q 'pub fn load_standard()' "$file"
    touch "$file"
    (cd "$P/src"; timeout 650s cargo build -j8 --locked --release -p yu-core --features syntax --lib)
    for dir in reports bench alloc; do
        python3 -B "$P/$dir/compare.py" --link "$P/build/release" "$P/$dir/$side"
    done
    rm -r -- "$P/src"
}
verify() {
    local side=$1 part
    for part in cursors sites operands annotations expressions; do
        timeout 85s "$P/reports/$side" --report "$P"/"$part"/*.yu > "$P/$side.$part"
        cmp "$P/control.$part" "$P/$side.$part"
    done
    timeout 95s "$P/bench/$side" --public > "$P/$side.public"
    cmp "$P/control.public" "$P/$side.public"
    timeout 300s bash "$R/check.sh" "$P/reports" "$side"
    if [[ $side != control ]]; then
        sed "s@/final[.]@/$side.@g" "$R/verify.sh" | bash -s -- "$P/reports"
        for part in cursors sites operands annotations expressions; do
            echo "$part"
            python3 -B "$M/compare_reports.py" "$P/control.$part" "$P/$side.$part"
        done
    fi
}
for side in control graph final; do
    build "$side"
    time timeout 65s taskset -c "$cpu" "$P/alloc/$side" "${files[@]}" "$P/inputs/weak.yu" > "$P/$side.csv"
    cat "$P/$side.csv"
    verify "$side"
done
python3 -B "$P/profile/compare.py" --link "$P/build/release" "$P/profile/final"
rm -r -- "$P/build" "$P/alloc" "$P/reports"
time timeout 65s taskset -c "$cpu" "$P/profile/final" > "$P/pcs" 2>"$P/address"
python3 -B "$V/symbols.py" "$P"
rm -r -- "$P/profile" "$P/pcs"
time timeout 300s taskset -c "$timing_cpu" python3 -B "$P/time.py" "$P" > "$P/samples.csv"
cat "$P/samples.csv"
python3 -B "$W/stats.py" "$P"
