#!/usr/bin/env bash
set -euo pipefail
[[ $# = 4 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
objects=$(realpath "$3")
gitRepo=$(realpath "$4")
pin=5000431825d0f1bb0aac32d4f765054f8a57eaa2
for m in Common CommonRowHeadFlow CommonRowHeadSolver RowFlowSchemes; do
  test -s "$objects/Yulang/$m.olean"
  expected=$(GIT_NO_LAZY_FETCH=1 git -C "$gitRepo" rev-parse "$pin:lean/Yulang/$m.lean")
  test "$(git hash-object -- "$gitRepo/lean/Yulang/$m.lean")" = "$expected"
  printf 'Pinned dependency %s %s\n' "$m" "$expected"
done
export LEAN_PATH="$objects"
file="$repo/lean/Yulang/I138AstRelayAllRows672.lean"
"$lean" --root="$repo/lean" --deps "$file" | grep -Fx "$objects/Yulang/CommonRowHeadSolver.olean" >/dev/null
"$lean" --root="$repo/lean" -j 1 --trust=0 -DwarningAsError=true "$file"
