#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  printf 'Usage: bash %s <C672 freeze worktree>\n' "$0" >&2
  exit 2
fi

freeze=3154f6ee55dd7b19733d73aa448cf1226579e815
dot_tree=$(realpath "$1")
audit_dir=$(dirname "$(realpath "$0")")
[[ $(git -C "$dot_tree" rev-parse HEAD) == "$freeze" ]]
git -C "$dot_tree" diff --exit-code HEAD -- lean notes/design/i138-c672
scratch=$(mktemp -d "${TMPDIR:-/tmp}/yulang-c672-audit.XXXXXXXX")
trap 'rm -r -- "$scratch"' EXIT

toolchain=leanprover/lean4:v4.35.0
lean=$(elan run "$toolchain" lean --print-prefix)/bin/lean
"$lean" --version
elan run "$toolchain" lake -d "$dot_tree/lean" build +Yulang.I138AstRelayAllRows672:olean

objects="$dot_tree/lean/.lake/build/lib/lean"
published="$dot_tree/notes/design/i138-c672"
bash "$published/replay.sh" "$dot_tree" "$lean" "$objects" "$dot_tree" |
  tee "$scratch/collaborator.txt"
diff -u "$published/replay.txt" "$scratch/collaborator.txt"
printf '%s\n' 'Published replay: exact match'

export LEAN_PATH="$scratch:$objects"
strict=(-j 1 --trust=0 -DwarningAsError=true --root="$audit_dir")
"$lean" "${strict[@]}" -o "$scratch/Fixtures.olean" "$audit_dir/Fixtures.lean"
"$lean" "${strict[@]}" "$audit_dir/Probes.lean"
