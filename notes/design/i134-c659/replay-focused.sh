#!/usr/bin/env bash
# A focused replay; does not invoke any full package build.
# bash replay-focused.sh /absolute/path/to/lean /absolute/path/to/validated-base-oleans
set -euo pipefail
lean=$(realpath "${1:?official Lean 4.35.0 required}")
base=$(realpath "${2:?validated C652-C658 module objects required}")
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp -as "$base/." "$out/"
find "$out" -type l -name '*659.*' -delete
export LEAN_PATH="$out"
opts=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version
while read -r sha size unit path; do
  [ "$unit" = bytes ] || continue
  [ "$(git hash-object "$repo/$path")" = "$sha" ]
  [ "$(wc -c < "$repo/$path")" -eq "$size" ]
done < "$here/fixture-manifest.txt"
for module in RowProvenance OriginalRowDecision; do
  path="Yulang/GeneralDeclarativeI65I74SurfaceA2I134${module}659"
  printf '\n=== %s ===\n' "$path"
  timeout 220s "$lean" "${opts[@]}" --root="$repo/lean" -o "$out/$path.olean" "$repo/lean/$path.lean"
done
timeout 120s "$lean" "${opts[@]}" --root="$repo/lean" "$repo/lean/Audit/I134OriginalRowDecision659.lean"
for module in EndpointBridge659 ReceiptGuard659 SharedGraph659 DecisionJoin659 ReadyWire659 \
    LeastRows659 HeadSlack659 DeclarationWindows659 CombinedModel659 PhysicalOrder659 \
    ActualEnvelope659 ActualIngress659 ActualReceipt659 LegacyAdapter659 JointIntroduction659 ActualNonselected659 \
    OccurrenceGuard659 AttachmentDomain659 AnchorSolvability659 ActualSolvability659 \
    NumericWindows659 Relocation659 ActualRelocation659 LegacyRoundtrip659 PureSolvability659 \
    K2Join659 K2Leaf659 ActualStrictFlow659; do
  printf '\n=== %s ===\n' "$module"
  timeout 180s "$lean" "${opts[@]}" --root="$here" -o "$out/$module.olean" "$here/$module.lean"
done
for module in Runtime659 K2Runtime659 LegacyRuntime659 OccurrenceRuntime659 FileIdentityRuntime659; do
  printf '\n=== %s ===\n' "$module"
  timeout 220s "$lean" "${opts[@]}" --root="$here" --run "$here/$module.lean"
done
echo 'C659 public focused replay PASS'
