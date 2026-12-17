#!/bin/sh
# Compile normal scripts with the test build and check the compiler's actual
# permission projections against the same expressions used by the proofs.
set -eu
if [ "$#" -gt 0 ]; then
  for file do
    case "$file" in
      *:*) echo "Input paths cannot contain a colon" >&2; exit 2 ;;
      /*) path=$file ;;
      *) path=$PWD/$file ;;
    esac
    inputs=${inputs:+$inputs:}$path
  done
  export YULANG_VISIBILITY_INPUTS="$inputs"
fi
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.RustSweep Yulang.SccKernel Yulang.SccMeasuredRead Yulang.PortProjection Yulang.GraphReplay Yulang.CallSite Yulang.FormalRoutes Yulang.ConsumerPlans Yulang.ReceiverScope Yulang.BypassSearch Yulang.TransferAudit Yulang.RestoredFrames Yulang.SignedCallback Yulang.PendingBarriers Yulang.WindowRecovery Yulang.WindowScriptNative Yulang.StructuralReadReplay
lake env lean --trust=0 --run RunRustVisibility.lean
lake env lean --trust=0 --run RunRustScript.lean
lake env lean --trust=0 --run RunRustSweep.lean
lake env lean --trust=0 -DwarningAsError=true RunGraphReplay.lean
lake env lean --trust=0 -DwarningAsError=true RunPlanReplay.lean
lake env lean --trust=0 -DwarningAsError=true RunRequestSearch.lean
# Use the same syntax profile as the full yu-core regression suite. Its
# fixed byte budget can reject valid nested inputs in a debug parser.
coverage="${YULANG_VISIBILITY_COVERAGE:-$out/inputs.tsv}"
YULANG_VISIBILITY_COVERAGE="$coverage" YULANG_VISIBILITY_REPORT="$out/Trace.lean" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_visibility_traces rows::graph::project::sweep::tests
test -s "$out/Trace.lean"
# Each example is one complete declaration. Bound the resident syntax trees
# and pending proofs without excluding large observations or sampling lines.
mkdir "$out/parts"
LC_ALL=C awk -v dir="$out/parts" '
  !/^example / {
    if (n) exit 1
    header = header $0 ORS
    next
  }
  !n || size + length($0) > 262144 {
    if (n) close(file)
    file = dir "/Trace" ++batch ".lean"
    printf "%s", header > file
    size = 0
  }
  { print > file; size += length($0) + 1; n++ }
  END { if (!n) exit 1 }
' "$out/Trace.lean"
LEAN_NUM_THREADS=2 lake env sh -c '
  printf "%s\0" "$@" | xargs -0 -n1 -P3 lean --trust=0 -DwarningAsError=true
' sh "$out"/parts/*.lean
echo "PASS $(grep -c '^example ' "$out/Trace.lean") distinct visibility projections"
if [ -n "${YULANG_VISIBILITY_INPUTS:-}" ]; then
  awk -F'\t' '
    { marks = "," $2 "," }
    marks ~ /,propagation,/ { passes++ }
    marks ~ /,row,/ { rows++ }
    marks ~ /,cut,/ { cuts++ }
    END {
      printf "%d extra inputs, files with propagation %d, row projection %d, callback cuts %d\n",
        NR, passes, rows, cuts
    }
  ' "$coverage"
fi
