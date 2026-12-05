#!/usr/bin/env bash
# Focused replay only. Requires Lean 4.35.0 and trusted pre-built
# dependencies for the C656/C657 design modules and prior Yulang library.
# Run as: bash replay-focused.sh /absolute/path/to/lean /absolute/path/to/base-oleans
set -euo pipefail
lean=$(realpath "${1:?Lean 4.35.0 executable required}")
base=$(realpath "${2:?C656/C657 and library olean directory required}")
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
# Lean resolves all modules in a namespace from one search root.
# Mirror exact old artifacts with links, but do not reuse C658 products.
cp -as "$base/." "$out/"
find "$out" -type l -name '*658.*' -delete
export LEAN_PATH="$out"
"$lean" --version
p=Yulang/GeneralDeclarativeI65I74SurfaceA2I134ProducerEvidence658
opts=(-j 1 --trust=0 -DwarningAsError=true)
timeout 180s "$lean" "${opts[@]}" --root="$repo/lean" -o "$out/$p.olean" "$repo/lean/$p.lean"
timeout 180s "$lean" "${opts[@]}" --root="$repo/lean" "$repo/lean/Audit/I134ProducerEvidence658.lean"
for p in ProducerEvidence658 FallbackWithProducer658 PacketChecks658 ProducerLocality658 \
    CompactNegative658 PhysicalEvidence658 WitnessLocality658 RawData658 RawByteSplit658 RawPrefix658 Raw658 \
    Spelling658 EntryChecks658 EntryFrames658 Entry658 Terminal658 Static658 Producer658 \
    Selection658 ActualReport658 ActualAnchors658 NominalBareGap658 BarePositions658 ActualBare658 NominalAbsence658 \
    NominalAbsenceAt658 WhereNoninspection658 WhereFieldCriterion658 \
    NominalNoDispatch658 ActualWhereWindows658 WhereRowBoundary658 ReportPriority658; do
  printf '\n=== %s ===\n' "$p"
  timeout 180s "$lean" "${opts[@]}" --root="$here" -o "$out/$p.olean" "$here/$p.lean"
done
for p in RetainedRuntime658 TamperRuntime658 CrossFileRuntime658 TerminalLocalityRuntime658 \
    AmbiguityRuntime658 RowLocalityRuntime658 BareNominalRuntime658 NominalAbsenceRuntime658 WhereSourceRuntime658; do
  printf '\n=== %s ===\n' "$p"
  timeout 180s "$lean" "${opts[@]}" --root="$here" --run "$here/$p.lean"
done
printf '\nC658 focused replay PASS\n'
