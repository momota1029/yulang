#!/bin/sh
# Independently check all numeric decisions, the transported facts at
# every live port and the initialization cut for each deferred reader.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.InstantiatedReplay Yulang.TransportReplay Yulang.CaptureFrontier Yulang.ChainReplay Yulang.DispatchRegisters Yulang.ResolvedMemberRequirements
lake env lean --trust=0 --run RunRustPacked.lean
YULANG_TRANSITIVE_MEMBER_REPORT="$out/TransitiveMembers.lean" \
YULANG_DIRECT_MEMBER_REPORT="$out/DirectMembers.lean" \
YULANG_REGISTER_REPORT="$out/Registers.lean" \
YULANG_CHAIN_REPORT="$out/Chain.lean" \
  YULANG_DISPATCH_REPORT="$out/Dispatch.lean" YULANG_FRONTIER_REPORT="$out/Frontier.lean" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- check_dispatch_traces check_direct_member_requirements check_transitive_member_requirements
test "$(grep -c ' = false := by decide +kernel' "$out/Dispatch.lean")" -eq 5
test "$(grep -c ' = false := by decide +kernel' "$out/Frontier.lean")" -ge 6
test "$(grep -c ' = false := by decide +kernel' "$out/Chain.lean")" -eq 5
test "$(grep -c ' = false := by decide +kernel' "$out/Registers.lean")" -eq 3
test "$(grep -c ' = true := by decide +kernel' "$out/DirectMembers.lean")" -ge 2
test "$(grep -c ' = false := by decide +kernel' "$out/DirectMembers.lean")" -ge 3
test "$(grep -c ' = true := by decide +kernel' "$out/TransitiveMembers.lean")" -ge 1
test "$(grep -c ' = false := by decide +kernel' "$out/TransitiveMembers.lean")" -ge 3
for kind in Dispatch Frontier Chain Registers DirectMembers TransitiveMembers; do
    file="$out/$kind.lean"
    LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
    echo "PASS $kind $(grep -c ' = true := by decide +kernel' "$file") distinct, $(grep -c ' = false := by decide +kernel' "$file") altered measurements"
done
echo "Including $(grep -c 'TransportReplay.check .* = true ' "$out/Dispatch.lean") instances with transport replay"
