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
lake build --wfail Yulang.BoundaryCut Yulang.CallbackEvidence Yulang.RemovedKeys Yulang.SchemeRow Yulang.CallbackIndex Yulang.PropagationReplay Yulang.VisitIndex Yulang.CallbackClosure Yulang.CallbackStep Yulang.ExitTable Yulang.BoundaryShape Yulang.BoundaryRegistration Yulang.RowPropagation Yulang.RustVisibility Yulang.RestoredFrames Yulang.SignedCallback Yulang.PendingBarriers
lake env lean --trust=0 --run RunRustVisibility.lean
YULANG_VISIBILITY_REPORT="$out/Trace.lean" cargo test --locked -p yu-core \
  --features syntax --lib check_visibility_traces
test -s "$out/Trace.lean"
lake env lean --trust=0 "$out/Trace.lean"
echo "PASS $(grep -c '^example ' "$out/Trace.lean") distinct visibility projections"
