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
P=notes/verification/2027-01-01-expression-sharing
B=notes/verification/2027-01-01-body-constraints
U=notes/verification/2027-01-01-signed-closure
J=notes/verification/2027-01-01-instance-quotient
X=notes/verification/2027-01-01-shared-instance
H=notes/verification/2027-01-01-fused-application
Y=notes/verification/2027-01-01-inference-strategy
O=notes/verification/2027-01-01-symbolic-values
Q=notes/verification/2027-01-01-direct-signatures
C=notes/verification/2027-01-01-structural-cut
control=d49fd005ca6015e226fe6c437a4db38bf8daac11
final=2816100ea2d1f8803ad48a79aff434c890e23b3f
if [[ ${INITIAL:-0} == 1 ]]; then
  final=1e5e81effd70ee76fafaf6528ce112c5b377196d
fi
tmp=$(mktemp -d /tmp/yu-structural-cut-XXXXXXXX)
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
python3 -B "$P/inputs.py" "$tmp/products"
python3 -B "$B/inputs.py" "$tmp/residual"
python3 -B "$B/layouts.py" "$tmp/layouts"
python3 -B "$U/inputs.py" "$tmp"
python3 -B "$J/heads.py" "$tmp/heads"
python3 -B "$X/inputs.py" "$tmp"
python3 -B "$H/inputs.py" "$tmp"
python3 -B "$P/aliases.py" "$tmp/aliases"
python3 -B "$Y/calls.py" "$tmp/matched"
python3 -B "$O/values.py" "$tmp/values"
python3 -B "$O/chain.py" "$tmp/forward"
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
python3 -B "$Q/direct_cases.py" "$tmp/direct"
python3 -B "$Q/paths.py" "$tmp/paths"
python3 -B "$C/obstacle.py" "$tmp/obstacles"
python3 -B "$C/records.py" "$tmp/demands"
files=(examples/{stats/stationarity,stats/regression,bioc/pcatools,21_streaming_fit,22_variable_fit}.yu
  examples/{0[1-9],1[0-9],20,23}_*.yu tools/script-time/{dense,mix,poly,sum}.yu)
for label in algebra branches tuples records projections calls arrows callbacks callbacks2 choices maps processors strings2; do
  files+=("$tmp/inputs/$label.yu")
done
for side in control final; do
  dir="$tmp/source-$side"
  mkdir "$dir"
  git archive "${!side}" | tar -x -C "$dir"
  export CARGO_TARGET_DIR="$tmp/target-$side"
  (cd "$dir" && cargo build --locked -j3 --release -p yu-core --lib --features syntax)
  python3 -B "$tmp/main/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/$side"
  "$tmp/$side" --report "$tmp"/inputs/*.yu "$tmp"/cases/*.yu "$tmp"/diffs/*.yu \
    "$tmp"/fronts/*.yu "$tmp"/extra/*.yu "$tmp"/scales/mixed0*.yu "$tmp"/order/*.yu > "$tmp/$side.all"
  "$tmp/$side" --report "$tmp"/joint/*.yu > "$tmp/$side.joint"
  "$tmp/$side" --report "$tmp"/shared/*.yu > "$tmp/$side.shared"
  "$tmp/$side" --report "$tmp"/depth/*.yu "$tmp"/probes/*.yu > "$tmp/$side.walk"
  "$tmp/$side" --report "$tmp"/chains/*.yu > "$tmp/$side.chains"
  "$tmp/$side" --report "$tmp"/slicing/*.yu > "$tmp/$side.slice"
  "$tmp/$side" --report "$tmp"/products/*.yu "$tmp"/aliases/*.yu > "$tmp/$side.products"
  "$tmp/$side" --report "$tmp"/residual/*.yu > "$tmp/$side.residual"
  "$tmp/$side" --report "$tmp"/layouts/*.yu > "$tmp/$side.layouts"
  "$tmp/$side" --report "$tmp"/cross/*.yu > "$tmp/$side.cross"
  "$tmp/$side" --report "$tmp"/width/*.yu > "$tmp/$side.width"
  "$tmp/$side" --report "$tmp"/heads/*.yu > "$tmp/$side.heads"
  "$tmp/$side" --report "$tmp"/mixed/*.yu "$tmp"/reuse/*.yu > "$tmp/$side.mixed"
  "$tmp/$side" --report "$tmp"/spines/*.yu "$tmp"/flat/*.yu > "$tmp/$side.spines"
  "$tmp/$side" --report "$tmp"/interleave/*.yu > "$tmp/$side.interleave"
  "$tmp/$side" --report "$tmp"/matched/*.yu > "$tmp/$side.matched"
  "$tmp/$side" --report "$tmp"/values/*.yu > "$tmp/$side.values"
  "$tmp/$side" --report "$tmp"/forward/*.yu > "$tmp/$side.forward"
  "$tmp/$side" --report "$O/recursion.yu" > "$tmp/$side.recursion"
  "$tmp/$side" --report "$tmp"/direct/*.yu > "$tmp/$side.direct"
  "$tmp/$side" --report "$tmp"/paths/*.yu > "$tmp/$side.paths"
  "$tmp/$side" --report "$tmp"/obstacles/*.yu > "$tmp/$side.obstacles"
  "$tmp/$side" --report "$tmp"/demands/*.yu > "$tmp/$side.demands"
  "$tmp/$side" --check > "$tmp/$side.check"
  python3 -B "$tmp/alloc/compare.py" --link "$CARGO_TARGET_DIR/release" "$tmp/alloc/$side"
  "$tmp/alloc/$side" "${files[@]}" > "$tmp/alloc-$side.csv"
done
cmp "$tmp/control.check" "$tmp/final.check"
for sample in all joint shared walk chains slice products residual layouts cross width heads mixed spines interleave matched values forward recursion direct paths obstacles demands; do
  cmp "$tmp/control.$sample" "$tmp/final.$sample"
  python3 -B "$M/compare_reports.py" "$tmp/control.$sample" "$tmp/final.$sample"
done
for side in control final; do
  export CARGO_TARGET_DIR="$tmp/target-$side"
  dir="$tmp/source-$side"
  python3 -B "$C/work.py" "$dir"
  (cd "$dir" && CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -j3 -p yu-core \
    --features syntax --example inference_work)
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "${files[@]}" > "$tmp/$side.csv"
  # Warm the prelude separately. The two deeper files hit the parser's
  # nesting limit and are only used for report comparisons.
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "$tmp/forward/forward000.yu" \
    "$tmp"/forward/forward0[0-3]*.yu > "$tmp/forward-$side.raw"
  awk -F, 'NR==1 || ($1 == "forward000" && $2 == "bodies" && ++n==2) || n>=2' \
    "$tmp/forward-$side.raw" > "$tmp/forward-$side.csv"
  "$CARGO_TARGET_DIR/debug/examples/inference_work" "$tmp/forward/forward000.yu" "$tmp"/paths/*.yu > "$tmp/paths-$side.raw"
  awk -F, 'NR==1 || $1!="forward000"' "$tmp/paths-$side.raw" > "$tmp/paths-$side.csv"
done
python3 -B "$M/work.py" compare "$tmp/alloc-control.csv" "$tmp/alloc-final.csv"
python3 -B "$C/counts.py" "$tmp"
if [[ ${MEASURE:-0} != 1 ]]; then exit 0; fi
timeout 180s taskset -c "${CPU:-4}" "$tmp/control" --pair "$tmp/final" > "$tmp/control.jsonl"
if [[ ${EXTEND:-0} != 1 ]]; then
  python3 -B "$M/summary.py" "$tmp/control.jsonl" --suite
  python3 -B "$M/summary.py" "$tmp/control.jsonl" --suite --wall
  exit 0
fi
timeout 140s taskset -c "${CPU:-4}" python3 -B "$N/extend.py" "$tmp/control.jsonl" "$tmp/control" "$tmp/final" > "$tmp/extra.jsonl"
for metric in '' '--wall'; do
  python3 -B "$M/summary.py" "$tmp/control.jsonl" --suite $metric
  python3 -B "$M/summary.py" "$tmp/control.jsonl" --extra "$tmp/extra.jsonl" --suite $metric
done
