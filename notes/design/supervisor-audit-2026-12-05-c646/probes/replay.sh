#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 4 ]]; then
  printf 'Usage: bash %s C646_PROOF C645_HANDOFF PUBLISHED STRICT_BUILD\n' "$0" >&2
  exit 2
fi

audit=$(realpath "$(dirname "$0")/..")
prior=$(realpath "$audit/../supervisor-audit-2026-12-05-c645")
proof=$(realpath "$1")
c645=$(realpath "$2")
published=$(realpath "$3")/notes/design
build=$(realpath "$4")
logs="$build/replay-c646"
mkdir -p "$logs"
export LEAN_PATH="$build/objects"
export TMPDIR="$build" TMP="$build" TEMP="$build"
lean=(elan run leanprover/lean4:v4.35.0 lean -j 1 --trust=0 -DwarningAsError=true)
original="$prior/fixtures/role-late-default-holder.yu"

cd "$proof/lean"
test "$(git hash-object "$original")" = 0b63ed3aa24ee28f7a3962fd90ce945b26f9ba9c
cmp "$original" "$proof/notes/design/i132-c646/fixtures/role-late-default-holder.yu"

replay() {
  local module=$1 expected=$2 count=$3
  local log="$logs/$module.log"
  "${lean[@]}" "--root=$proof/lean" --run "Audit/$module.lean" >"$log" 2>"$log.stderr"
  test ! -s "$log.stderr"
  test "$(rg -c '^PASS ' "$log")" = "$count"
  cmp "$log" "$published/$expected"
  sha256sum "$log"
}

replay I132C646Runtime i132-c646/runtime.txt 25
printf '291ce46c039a6605cd4ed450e4a2ca94fc5190e77d209c84ea88301519087be4  %s\n' \
  "$logs/I132C646Runtime.log" | sha256sum --check
replay I125C642ScopeRuntime i125-c642/runtime.txt 15
replay I125C643KnownRuntime i125-c643/known-runtime.txt 15
replay I130C645Runtime i130-c645/runtime.txt 20
replay I126C635Runtime i125-c643/compat635.txt 43
replay I127C640Runtime i125-c643/compat640.txt 12

"${lean[@]}" "--root=$proof/lean" Audit/I132C646Axioms.lean >"$logs/published-axioms.log"
cmp "$logs/published-axioms.log" "$published/i132-c646/axioms.txt"
sha256sum "$logs/published-axioms.log"

bash "$prior/probes/replay.sh" "$c645" "$build" >"$logs/c645-unchanged.log"
for pair in 'axioms axioms' 'directions directions' 'independent-runtime runtime'; do
  read -r old expected <<<"$pair"
  cmp "$build/replay/$old.log" "$published/i132-c646/supervisor-$expected.txt"
done

"${lean[@]}" "--root=$audit/probes" "$audit/probes/Directions.lean" | tee "$logs/directions.log"
"${lean[@]}" "--root=$audit/probes" --run "$audit/probes/Runtime.lean" \
  "$original" "$audit/fixtures" "$proof/notes/design" | tee "$logs/runtime.log"
