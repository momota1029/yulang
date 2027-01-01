#!/usr/bin/env bash
# Run at the repository root. The timing harness uses one logical CPU.
set -euo pipefail
M=notes/verification/2026-12-31-main-inference
N=notes/verification/2026-12-31-symbolic-opening
K=notes/verification/2026-12-31-single-list-table
L=notes/verification/2026-12-31-operator-sharing
V=notes/verification/2026-12-31-probe-sharing
W=notes/verification/2026-12-31-syntax-walk
Z=notes/verification/2027-01-01-solve-sharing
B=notes/verification/2027-01-01-expression-sharing
control=969a1f6597a8cd636ed4b48f5f61dc73203be53b
initial=f5dfabf1b38bd335409e8084d9a2ffa2fe42aaa4
final=8a3c07c40ce2bfdabea18a62ae116ca760767183
tmp=$(mktemp -d /tmp/yu-expressions-XXXXXXXX)
trap 'rm -r -- "$tmp"' EXIT
export YUAMI_CACHE=off YULANG_CACHE=off YUAMI_WIDE_PROBE=1
export YUAMI_WORKLOAD="$tmp/inputs" RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
python3 -B "$V/cases.py" "$tmp"
python3 -B "$M/programs.py" "$tmp/inputs"
python3 -B "$M/differential.py" "$tmp/diffs"
python3 -B "$M/frontiers.py" "$tmp/fronts"
python3 -B "$N/chains.py" "$tmp/scales"
python3 -B "$N/boundaries.py" "$tmp/extra"
python3 -B "$K/list_order.py" "$tmp/order"
python3 -B "$L/operators.py" "$tmp/joint"
python3 -B "$W/inputs.py" "$tmp"
python3 -B "$Z/chains.py" "$tmp/chains"
python3 -B "$B/inputs.py" "$tmp/products"
python3 -B "$B/aliases.py" "$tmp/aliases"
mkdir "$tmp/main" "$tmp/alloc" "$tmp/shared"
cat > "$tmp/shared/pair.yu" <<'YU'
struct pair {lo: int, hi: int}
my p = pair {lo: 1, hi: 2}
say: ([p], 0, p)
YU
cat > "$tmp/shared/range.yu" <<'YU'
my xs = (0..<131).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> (x,(0..<2))
my (a,b) = ys[0]
say: b
YU
mkdir "$tmp/slicing"
cat > "$tmp/slicing/explicit.yu" <<'YU'
my $s = 0
for j in 1..2048:
    my i = std::int::mod j 5
    &s += (std::text::str::index_range "abcdefgh" (i..<(i+3))).len
say $s
YU
cat > "$tmp/slicing/implicit.yu" <<'YU'
my $s = 0
for j in 1..2048:
    my i = std::int::mod j 5
    &s += ("abcdefgh"[i..<(i+3)]).len
say $s
YU
cp "$M/probe.rs" "$tmp/compare.py" "$tmp/main/"
cp "$N/alloc.rs" "$tmp/alloc/probe.rs"
cp "$tmp/compare.py" "$tmp/alloc/"
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
  files+=("$tmp/inputs/$label.yu")
done
mkdir "$tmp/combo"
cp "$tmp/compare.py" "$tmp/combo/"
sed '/^    cases$/i\    let products = generated.parent().unwrap().join("products");\n    for name in ["narrow10", "wide10", "duplicate10"] {\n        cases.push(input(name, 128, [products.join(format!("{name}.yu"))]));\n    }' "$M/probe.rs" > "$tmp/combo/probe.rs"
for side in control initial final; do
  dir="$tmp/source-$side"
  mkdir "$dir"
  bash "$W/archive.sh" "${!side}" | tar -x -C "$dir"
  export CARGO_TARGET_DIR="$tmp/target-$side"
  (cd "$dir" && cargo build --locked -j3 --release -p yu-core --lib --features syntax)
  python3 -B "$tmp/main/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/$side"
  if [[ $side == initial ]]; then
    continue
  fi
  python3 -B "$tmp/combo/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/combo/$side"
  "$tmp/$side" --report "$tmp"/inputs/*.yu "$tmp"/cases/*.yu "$tmp"/diffs/*.yu \
    "$tmp"/fronts/*.yu "$tmp"/extra/*.yu "$tmp"/scales/mixed0*.yu "$tmp"/order/*.yu > "$tmp/$side.all"
  "$tmp/$side" --report "$tmp"/joint/*.yu > "$tmp/$side.joint"
  "$tmp/$side" --report "$tmp"/shared/*.yu > "$tmp/$side.shared"
  "$tmp/$side" --report "$tmp"/depth/*.yu "$tmp"/probes/*.yu > "$tmp/$side.walk"
  "$tmp/$side" --report "$tmp"/chains/*.yu > "$tmp/$side.chains"
  "$tmp/$side" --report "$tmp"/slicing/*.yu > "$tmp/$side.slice"
  "$tmp/$side" --report "$tmp"/products/*.yu > "$tmp/$side.products"
  "$tmp/$side" --report "$tmp"/aliases/*.yu > "$tmp/$side.aliases"
  "$tmp/$side" --check > "$tmp/$side.check"
  python3 -B "$tmp/alloc/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/alloc/$side"
  "$tmp/alloc/$side" "${files[@]}" > "$tmp/alloc-$side.csv"
done
cmp "$tmp/control.check" "$tmp/final.check"
for sample in all joint shared walk chains slice products aliases; do
  cmp "$tmp/control.$sample" "$tmp/final.$sample"
  python3 -B "$M/compare_reports.py" "$tmp/control.$sample" "$tmp/final.$sample"
done
for side in control final; do
  export CARGO_TARGET_DIR="$tmp/target-$side"
  dir="$tmp/source-$side"
  python3 -B "$B/work.py" "$dir"
  (cd "$dir" && CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -j3 -p yu-core \
    --features syntax --example inference_work)
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" > "$tmp/$side.csv"
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "$tmp"/products/*.yu > "$tmp/$side-products.csv"
done
python3 -B "$M/work.py" compare "$tmp/control.csv" "$tmp/final.csv"
python3 -B "$M/work.py" compare "$tmp/alloc-control.csv" "$tmp/alloc-final.csv"
for side in control final; do
  awk -F, '$2 == "expanded" {print $1, $3}' "$tmp/$side-products.csv"
done
# First measurement, before delaying the row index.
mkdir "$tmp/first"
cp "$tmp/control" "$tmp/first/control"
cp "$tmp/initial" "$tmp/first/final"
ln -s "$tmp/inputs" "$tmp/first/inputs"
ln -s "$tmp/products" "$tmp/first/products"
timeout 60s taskset -c "${CPU:-10}" python3 -B "$B/time_products.py" "$tmp/first" > "$tmp/initial-products.jsonl"
timeout 100s taskset -c "${CPU:-10}" "$tmp/control" --pair "$tmp/initial" > "$tmp/initial.jsonl"
# Rerun with all 23 groups. Keep the three product cases out of the ordinary total.
timeout 100s taskset -c "${CPU:-10}" "$tmp/combo/control" --pair "$tmp/combo/final" > "$tmp/combined.jsonl"
grep -Ev '"case":"(narrow10|wide10|duplicate10)"' "$tmp/combined.jsonl" > "$tmp/control.jsonl"
grep -E '"case":"(narrow10|wide10|duplicate10)"' "$tmp/combined.jsonl" > "$tmp/products.jsonl"
sed "s/20 groups/3 groups/g; s/len(groups) != 20/len(groups) != 3/g" "$M/summary.py" > "$tmp/products-summary.py"
for metric in '' '--wall'; do
  for cases in initial-products products; do
    python3 -B "$tmp/products-summary.py" "$tmp/$cases.jsonl" $metric
  done
  for cases in initial control; do
    python3 -B "$M/summary.py" "$tmp/$cases.jsonl" --suite $metric
  done
done
