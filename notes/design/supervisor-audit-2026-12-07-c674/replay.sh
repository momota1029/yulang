#!/usr/bin/env bash
set -euo pipefail

audit_dir=$(dirname "$(realpath "$0")")
audit_repo=$(git -C "$audit_dir" rev-parse --show-toplevel)
dot_tree=$(realpath "${1:?Usage: bash replay.sh DOT_WORKTREE}")
frozen=189e3fc97f6ddbb384de6aa8e457ec3df9b03791
recorded_pin=5000431825d0f1bb0aac32d4f765054f8a57eaa2
record_dir="$dot_tree/notes/design/i140-c674"
toolchain=leanprover/lean4:v4.35.0
lean_bin=$(elan run "$toolchain" lean --print-prefix)/bin/lean
scratch=$(mktemp -d "${TMPDIR:-/tmp}/yulang-c674-audit.XXXXXXXX")
printf 'Replay files: %s\n' "$scratch"

# Rebuild the collaborator's focused workspace and compare its recorded output.
python3 "$record_dir/replay.py" --pin "$recorded_pin" "$audit_repo" "$lean_bin" \
  "$dot_tree/lean" "$dot_tree/lean/Yulang/I139DeclaredAstRelayAllRows673.lean" \
  "$scratch/focused" | tee "$scratch/replay.txt"
diff -u "$record_dir/replay.txt" "$scratch/replay.txt"

# Check that all sources used by the replay match the frozen dot worktree.
while read -r tag blob module; do
  [[ "$tag" == SOURCE ]] || continue
  path="lean/${module//./\/}.lean"
  [[ "$(git -C "$audit_repo" rev-parse "$frozen:$path")" == "$blob" ]]
  [[ "$(git -C "$dot_tree" hash-object "$path")" == "$blob" ]]
done < "$scratch/replay.txt"

# Elaborate the independent audit against the same freshly built objects.
cd "$audit_dir"
export LEAN_PATH="$scratch/focused/obj"
strict=(-j 1 --trust=0 -DwarningAsError=true)
elan run "$toolchain" lean "${strict[@]}" -o "$LEAN_PATH/Fixtures.olean" Fixtures.lean
elan run "$toolchain" lean "${strict[@]}" Probes.lean
elan run "$toolchain" lean "${strict[@]}" Dependencies.lean
