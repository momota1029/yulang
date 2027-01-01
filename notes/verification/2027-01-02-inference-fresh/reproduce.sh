#!/usr/bin/env bash
# Run from the repository root on Linux x86_64, with main history.
set -euo pipefail
N=notes/verification
M=$N/2026-12-31-main-inference
R=$N/2027-01-01-inference-reuse
D=$N/2027-01-01-inference-cold
Z=$N/2027-01-01-inference-entry
W=$N/2027-01-02-inference-fresh
control=b74aed17ecf7d4f6f551196cc8e1649d66e3c65a
graph=4621836ea4bf961c4f295c042470c4bbad9ae629
final=fc51659822be0c5b2008d2196a70a8f2b4a3cd2a
cpu=${CPU:-10}
P=$(mktemp -d "${TMPDIR:-/tmp}/yu-fresh.XXXXXXXX")
trap 'rm -r -- "$P"' EXIT
unset YUAMI_STANDARD_HEADERS
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1 YUAMI_WORKLOAD="$P/inputs"
export RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8 CARGO_TARGET_DIR="$P/build"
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
build_revision() {
    local src="$P/$2" file=crates/yu-core/src/effect/nominal/syntax/prelude.rs
    mkdir "$src"
    bash "$W/archive.sh" "$1" | tar -C "$src" -xf -
    if [[ $2 == from ]]; then
        sed -i 's/pub(super) fn load_standard()/pub fn load_standard()/' "$src/$file"
        grep -q 'pub fn load_standard()' "$src/$file"
    fi
    touch "$src/$file"
    (cd "$src" && timeout 650s cargo build --locked -j7 --release -p yu-core --features syntax --lib)
    rm -r -- "$src"
}
link_worker() {
    python3 -B "$P/$1/compare.py" --link "$P/build/release" "$P/$1/$2"
}
verify() {
    local side=$1 part
    link_worker bench "$side"
    link_worker reports "$side"
    for part in cursors sites operands annotations; do
        timeout 85s "$P/reports/$side" --report "$P"/"$part"/*.yu > "$P/$side.$part"
        cmp "$P/control.$part" "$P/$side.$part"
    done
    timeout 95s "$P/bench/$side" --public > "$P/$side.public"
    cmp "$P/control.public" "$P/$side.public"
    timeout 300s bash "$R/check.sh" "$P/reports" "$side"
}
build_revision "$control" tree
python3 -B "$W/profile.py" "$P"
link_worker profile control
time timeout 65s taskset -c "$cpu" "$P/profile/control" examples/stats/stationarity.yu > "$P/backtrace" 2>"$P/info"
tail -1 "$P/info"
python3 -B "$W/fold.py" "$P"
rm -r -- "$P/profile" "$P/backtrace"
verify control
python3 -B "$W/measure-prep.py" "$P"
for side in control graph final; do
    build_revision "${!side}" from
    link_worker alloc "$side-fresh"
    link_worker bench "$side-fresh"
    time timeout 65s taskset -c "$cpu" "$P/alloc/$side-fresh" "${files[@]}" "$P/inputs/weak.yu" > "$P/$side.csv"
    cat "$P/$side.csv"
done
time timeout 300s taskset -c "$cpu" python3 -B "$W/time.py" "$P" > "$P/samples.csv"
cat "$P/samples.csv"
python3 -B "$W/stats.py" "$P"
rm -r -- "$P/alloc" "$P/bench/"*-fresh
python3 -B "$R/prepare.py" "$P"
# verify.sh expects a pair named control and final. This second report
# is from graph, the selected version, without the visibility change.
build_revision "$graph" tree
verify final
bash "$R/verify.sh" "$P/reports"
for part in cursors sites operands annotations; do
    python3 -B "$M/compare_reports.py" "$P/control.$part" "$P/final.$part"
done
