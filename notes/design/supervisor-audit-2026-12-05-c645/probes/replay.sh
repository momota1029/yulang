#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  printf 'Usage: bash %s HANDOFF_CHECKOUT STRICT_BUILD_DIR\n' "$0" >&2
  exit 2
fi
audit=$(realpath "$(dirname "$0")/..")
handoff=$(realpath "$1")
build=$(realpath "$2")
export LEAN_PATH="$build/objects"
export TMPDIR="$build" TMP="$build" TEMP="$build"
cd "$handoff/lean"
lean=(elan run leanprover/lean4:v4.35.0 lean -j 1 --trust=0 -DwarningAsError=true)
logs="$build/replay"
mkdir -p "$logs"

replay() {
  local module=$1 expected=$2 count=$3
  local log="$logs/$module.log"
  "${lean[@]}" "--root=$handoff/lean" --run "Audit/$module.lean" >"$log" 2>"$log.stderr"
  cmp "$log" "$handoff/notes/design/$expected"
  test "$(rg -c '^PASS ' "$log")" = "$count"
  sha256sum "$log"
}

replay I130C645Runtime i130-c645/runtime.txt 20
printf '5643a4bdaca1303feccfd75fb8bd3f9254511c9c0855e410336af4bf80c4225e  %s\n' \
  "$logs/I130C645Runtime.log" | sha256sum --check
replay I125C643KnownRuntime i125-c643/known-runtime.txt 15
replay I126C635Runtime i125-c643/compat635.txt 43
cmp "$logs/I126C635Runtime.log" "$handoff/notes/design/i126-c635/runtime.txt"
replay I127C640Runtime i125-c643/compat640.txt 12
cmp "$logs/I127C640Runtime.log" "$handoff/notes/design/i127-c640/runtime-new.txt"

"${lean[@]}" "--root=$handoff/lean" Audit/I130C645Axioms.lean >"$logs/published-axioms.log"
cmp "$logs/published-axioms.log" "$handoff/notes/design/i130-c645/axioms.txt"
sha256sum "$logs/published-axioms.log"

"${lean[@]}" "--root=$audit/probes" "$audit/probes/Axioms.lean" | tee "$logs/axioms.log"
"${lean[@]}" "--root=$audit/probes" --run "$audit/probes/Directions.lean" \
  "$handoff/notes/design/i126-c635/fixtures/direct-right-recursive-endpoint.yu" | tee "$logs/directions.log"
"${lean[@]}" "--root=$audit/probes" --run "$audit/probes/Runtime.lean" \
  "$audit/fixtures" | tee "$logs/independent-runtime.log"
