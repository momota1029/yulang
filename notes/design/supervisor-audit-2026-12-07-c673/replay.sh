#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'Usage: bash %s <C673 terminal worktree>\n' "$0" >&2
  exit 2
fi

audit_dir=$(dirname "$(realpath "$0")")
audit_repo=$(git -C "$audit_dir" rev-parse --show-toplevel)
dots=$(realpath "$1")
freeze=f5a190b7e3dbb3933e78c30fb1e459d04ebb602d
terminal=63d69d6dad3a2e51f9fb58e5f4aa368f148e987c
module=lean/Yulang/I139DeclaredAstRelayAllRows673.lean
old_module=lean/Yulang/I138AstRelayAllRows672.lean

[[ $(git -C "$dots" rev-parse HEAD) == "$terminal" ]]
[[ $(git -C "$dots" rev-parse "$freeze:$module") == $(git -C "$dots" rev-parse "HEAD:$module") ]]
git -C "$dots" diff --exit-code HEAD -- lean notes/design/i139-c673

scratch=$(mktemp -d "${TMPDIR:-/tmp}/yulang-c673-audit.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
old_inputs="$scratch/old"
mkdir "$old_inputs"
cp "$dots/$old_module" "$old_inputs/"
cp "$audit_dir/../supervisor-audit-2026-12-06-c672/Fixtures.lean" \
   "$audit_dir/../supervisor-audit-2026-12-06-c672/Probes.lean" "$old_inputs/"

toolchain=leanprover/lean4:v4.35.0
lean=$(elan run "$toolchain" lean --print-prefix)/bin/lean
published="$dots/notes/design/i139-c673"
python3 "$published/replay.py" "$audit_repo" "$lean" --equivalent-lean-tree \
  --old-audit-inputs "$old_inputs" | tee "$scratch/published.txt"
diff -u "$published/replay.txt" "$scratch/published.txt"
printf '%s\n' 'Published strict replay: exact match'

# Check that Lake will build the same transitive repository sources as the strict replay.
dependency_count=0
while read -r kind label module_name blob; do
  if [[ "$kind $label" == 'Strict dependency' ]]; then
    source_path="lean/${module_name//./\/}.lean"
    [[ $(git -C "$dots" hash-object "$source_path") == "$blob" ]]
    ((dependency_count += 1))
  fi
done < "$scratch/published.txt"
[[ $dependency_count == 43 ]]

elan run "$toolchain" lake -d "$dots/lean" build --wfail +Yulang.I139DeclaredAstRelayAllRows673:olean
export LEAN_PATH="$scratch:$dots/lean/.lake/build/lib/lean"
strict=(-j 1 --trust=0 -DwarningAsError=true)
"$lean" "${strict[@]}" "$published/Matrix.lean" | tee "$scratch/matrix.txt"
diff -u "$published/matrix.txt" "$scratch/matrix.txt"
printf '%s\n' 'Published matrix: exact match'

"$lean" "${strict[@]}" --root="$audit_dir" -o "$scratch/Fixtures.olean" "$audit_dir/Fixtures.lean"
"$lean" "${strict[@]}" --root="$audit_dir" "$audit_dir/Probes.lean"
