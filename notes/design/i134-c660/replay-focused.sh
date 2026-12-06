#!/usr/bin/env bash
# Base objects: independently read-back C656/C657 and C659 focused products.
# bash replay-focused.sh /absolute/path/to/lean-4.35.0 /absolute/path/to/base-oleans
set -euo pipefail
lean=$(realpath "${1:?official Lean required}")
base=$(realpath "${2:?verified prior module objects required}")
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp -as "$base/." "$out/"
find "$out" -type l -name '*660.*' -delete
export LEAN_PATH="$out"
opts=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" --version
while read -r sha size unit path; do
  [ "$unit" = bytes ] || continue
  [ "$(git hash-object "$repo/$path")" = "$sha" ]
  [ "$(wc -c < "$repo/$path")" -eq "$size" ]
done < "$here/fixture-manifest.txt"
canonical=Yulang/GeneralDeclarativeI65I74SurfaceA2I134RecordView660
timeout -k 15s 210s "$lean" "${opts[@]}" --root="$repo/lean" -o "$out/$canonical.olean" "$repo/lean/$canonical.lean"
timeout -k 15s 130s "$lean" "${opts[@]}" --root="$repo/lean" "$repo/lean/Audit/I134RecordView660.lean"
for name in RecordView660 ReadyRecord660 ConcreteModels660 DemandExact660 ReadyDomain660 RecordModels660 CycleFiles660 CycleData660 CycleHead660 CycleWhere660 CycleMethod660 CycleLex660 CycleStatic660 CycleFinal660 VisibilityLedger660 AttachmentLedger660 WhereKind660 NonBorrow660 LiteralAntiBorrow660 ReleaseStable660 ReadinessGuard660; do
  printf '\n=== %s ===\n' "$name"
  timeout -k 15s 210s "$lean" "${opts[@]}" --root="$here" -o "$out/$name.olean" "$here/$name.lean"
done
timeout -k 15s 100s "$lean" "${opts[@]}" --root="$here" --run "$here/TestRuntime660.lean"
timeout -k 15s 100s "$lean" "${opts[@]}" --root="$here" --run "$here/DeferredRuntime660.lean"
echo 'C660 focused replay PASS'
