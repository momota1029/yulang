#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  printf 'Usage: bash %s SNAPSHOT STRICT_BUILD\n' "$0" >&2
  exit 2
fi

audit=$(realpath "$(dirname "$0")/..")
snapshot=$(realpath "$1")
build=$(realpath "$2")
logs="$build/replay"
mkdir -p "$logs"
export LEAN_PATH="$build/objects"
export TMPDIR="$build" TMP="$build" TEMP="$build"
lean=(elan run leanprover/lean4:v4.35.0 lean -j 1 --trust=0 -DwarningAsError=true)

cd "$snapshot/lean"
old="$snapshot/notes/design/i131-c648"
new="$snapshot/notes/design/i131-c649"
fixtures="$old/fixtures"

replay() {
  local module=$1 golden=$2
  shift 2
  local log="$logs/$module.log"
  "${lean[@]}" --run "Audit/$module.lean" "$@" >"$log" 2>"$log.stderr"
  test ! -s "$log.stderr"
  cmp "$log" "$golden"
  printf '%s (%s lines) ' "$module" "$(wc -l < "$log")"
  sha256sum "$log"
}

replay I131C648Runtime "$old/runtime.txt" "$fixtures"
replay I131C648LayoutStress "$old/layout-stress.txt" "$fixtures"
replay I131C648SourceInstances "$old/instances.txt" "$fixtures"
replay I132C646Runtime "$old/c646-unmodified.txt"
replay I130C645Runtime "$old/c645-unmodified.txt"
replay I125C643KnownRuntime "$old/c643-unmodified.txt"
replay I125C642ScopeRuntime "$old/c642-unmodified.txt"
replay I126C635Runtime "$old/c635-unmodified.txt"
replay I127C640Runtime "$old/c640-unmodified.txt"

for module in I131C648Axioms I131C648WhereAxioms I131C649Proof I131C649LiteralAxioms I131C649BundlePermutation; do
  "${lean[@]}" "Audit/$module.lean" >"$logs/$module.log" 2>"$logs/$module.stderr"
  test ! -s "$logs/$module.stderr"
  sha256sum "$logs/$module.log"
done

supplement() {
  local module=$1 expected=$2
  shift 2
  local log="$logs/$module.log"
  "${lean[@]}" --run "Audit/$module.lean" "$@" >"$log" 2>"$log.stderr"
  test ! -s "$log.stderr"
  diff -u <(awk '!/^exit=0$/' "$new/$expected") "$log"
  sha256sum "$log"
}
supplement I131C649SeparatorControls separator-controls.txt
supplement I131C649UpperUse upper-use.txt "$fixtures"
supplement I131C649BundleOrder bundle-order-controls.txt "$fixtures"

"${lean[@]}" "--root=$audit/probes" "$audit/probes/Directions.lean" | tee "$logs/Directions.log"
"${lean[@]}" "--root=$audit/probes" --run "$audit/probes/Runtime.lean" \
  "$audit/fixtures" | tee "$logs/Runtime.log"
