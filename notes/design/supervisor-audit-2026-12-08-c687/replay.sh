#!/usr/bin/env bash
set -euo pipefail

probe_dir=$(dirname "$(realpath "$0")")
cd "${1:?Usage: bash replay.sh DOT_WORKTREE [prepare|audit|probes|duplicate]}/lean"
export LEAN_NUM_THREADS=1
strict=(-j 1 --trust=0 -DwarningAsError=true)
design=../notes/design
manifest=$design/i143-c687-git-blob-manifest.txt
focused=Audit/I143C687Focused.lean
seal=f954678df619679f2d4a7b197b9d86f4f5fd0aa9

if [[ $(git rev-parse HEAD) != "$seal" ]]; then
  printf 'The replay requires the C687 seal %s.\n' "$seal" >&2
  exit 1
fi

declare -A seen=()
audits=()

visit_imports() {
  local file=$1 module path
  while read -r module; do
    path=${module//./\/}.lean
    if [[ ! ${seen[$path]+present} ]]; then
      seen[$path]=1
      visit_imports "$path"
      audits+=("$path")
    fi
  done < <(awk '$1 == "import" && $2 ~ /^Audit\./ {print $2}' "$file")
}

visit_imports "$focused"

prepare() {
  local module
  local targets=()
  while read -r module; do
    targets+=("+$module:olean")
  done < <(
    rg --no-filename -o -P '^import \KYulang\.\w+' \
      "$focused" "${audits[@]}" Audit/I142C677*.lean Audit/I143C678KernelReplay.lean |
      sort -u
  )
  lake --no-ansi build --wfail "${targets[@]}" \
    +Yulang.I143PackedRowFixture686:olean +Yulang.I143FreshKeyCopy686:olean
}

audit() {
  local hash path phase
  lake --version
  # The manifest includes the blob of the focused root in its header.
  while read -r hash path; do
    test "$(git hash-object "../$path")" = "$hash"
  done < <(awk '$1 ~ /^[0-9a-f]+$/ && length($1) == 40 {print $1, $2}' "$manifest")
  test "$(git hash-object "$focused")" = "$(awk '/^Focused source blob:/ {print $4}' "$manifest")"

  # Also rebuild the sealed proof sources under the explicit strict flags.
  for path in Yulang/I142ResolvedCore677.lean Yulang/I142ResolvedCoreSound677.lean \
      Yulang/I143ResolvedCoreResume678.lean; do
    lake env lean "${strict[@]}" "$path"
  done
  while read -r path; do
    lake env lean "${strict[@]}" "${path#lean/}"
  done < <(awk '$2 ~ /^lean\/Yulang\/.*\.lean$/ && length($1) == 40 {print $2}' "$manifest")

  lake env lean "${strict[@]}" Audit/I142C677.lean |
    tee /dev/stderr | diff -u "$design/i142-c677-freeze-audit.txt" -
  lake env lean "${strict[@]}" Audit/I142C677Sound.lean |
    tee /dev/stderr | diff -u "$design/i142-c677-soundness-audit.txt" -
  lake env lean "${strict[@]}" Audit/I143C678KernelReplay.lean

  # These audits are outside the Lake libraries. Emit their import objects
  # into the package build directory in the focused root's import order.
  mkdir -p .lake/build/lib/lean/Audit
  for path in "${audits[@]}"; do
    if [[ $path == Audit/I143C687*.lean ]]; then
      phase=${path#Audit/I143C687}
      lake env lean "${strict[@]}" -o ".lake/build/lib/lean/${path%.lean}.olean" "$path" |
        tee /dev/stderr | diff -u "$design/i143-c687-${phase%.lean}-strict.txt" -
    else
      lake env lean "${strict[@]}" -o ".lake/build/lib/lean/${path%.lean}.olean" "$path"
    fi
  done

  lake env lean "${strict[@]}" "$focused" | tee /dev/stderr |
    diff -u <(awk 'emit {print} /^## Combined focused root/ {emit = 1}' \
      "$design/i143-c687-focused-verification.txt") -
}

probes() {
  lake env lean "${strict[@]}" --run "$probe_dir/Probes.lean" "$@"
}

duplicate_field() (
  local build_dir object_paths
  local setup=.lake/build/ir/Yulang/I143VariantDecoder687.setup.json
  local objects=()
  build_dir=$(mktemp -d "${TMPDIR:-/tmp}/c687-native.XXXXXXXX")
  trap 'rm -f -- "$build_dir/duplicate.c" "$build_dir/duplicate.o" "$build_dir/duplicate"; rmdir -- "$build_dir"' EXIT
  lake --no-ansi build --wfail +Yulang.I143VariantDecoder687:dynlib
  # Lake's module setup lists this entry's transitive imports.
  object_paths=$(jq -r --arg ir "$PWD/.lake/build/ir" '.name, (.importArts | keys[]) |
    gsub("\\."; "/") | "\($ir)/\(.).c.o.export"' "$setup")
  mapfile -t objects <<< "$object_paths"
  lake env lean "${strict[@]}" -R "$probe_dir" -c "$build_dir/duplicate.c" \
    "$probe_dir/DuplicateField.lean"
  # Use relative outputs for linker scratch paths in workspaces containing percent signs.
  lake env bash -euc '
    cd "$1"
    shift
    leanc -O2 -c duplicate.c -o duplicate.o
    leanc -o duplicate duplicate.o "$@"
    ./duplicate
  ' duplicate "$build_dir" "${objects[@]}"
)

case ${2:-all} in
  prepare) prepare ;;
  audit) audit ;;
  probes) shift 2; probes "$@" ;;
  duplicate) duplicate_field ;;
  all) prepare; audit; probes; duplicate_field ;;
  *) printf 'Unknown replay phase %s\n' "$2" >&2; exit 2 ;;
esac
