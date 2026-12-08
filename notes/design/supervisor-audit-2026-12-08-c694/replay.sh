#!/usr/bin/env bash
set -euo pipefail

probe_dir=$(dirname "$(realpath "$0")")
cd "${1:?Usage: bash replay.sh DOT_WORKTREE [prepare|audit|probes|all]}/lean"
export LEAN_NUM_THREADS=1
strict=(-j 1 --trust=0 -DwarningAsError=true)
published=0a0acb2e59bcd1718b4a89af0ea8f96b599953a0
baseline=5ce716257
audits=(Audit/I144C69[0-4]*.lean)
probes=("$probe_dir/Probes.lean" "$probe_dir/Nested.lean")

git merge-base --is-ancestor "$published" HEAD
paths=(lean/Yulang lean/Audit lean/lakefile.toml lean/lean-toolchain)
test -z "$(git -C .. diff --name-only --diff-filter=DMRT "$published" HEAD -- "${paths[@]}")"
test -z "$(git -C .. status --porcelain --untracked-files=no -- "${paths[@]}")"

prepare() {
  local module
  local targets=()
  while read -r module; do
    targets+=("+$module:olean")
  done < <(awk '$1 == "import" && $2 ~ /^Yulang\./ {print $2}' "${audits[@]}" "${probes[@]}" | sort -u)
  lake --no-ansi build --wfail "${targets[@]}"
}

verify_axioms() {
  # An output row with no dependencies counts as an audited declaration.
  awk '
    function check(list, tokens, n, i) {
      gsub(/[][]/, "", list)
      n = split(list, tokens, /[[:space:],]+/)
      for (i = 1; i <= n; i++) {
        if (tokens[i] != "" && tokens[i] != "propext" &&
            tokens[i] != "Classical.choice" && tokens[i] != "Quot.sound") {
          print "Unexpected axiom:", tokens[i] > "/dev/stderr"
          bad = 1
        }
      }
      count++
    }
    /depends on axioms:/ {
      sub(/^.*depends on axioms: /, "")
      collecting = 1
      list = ""
    }
    collecting {
      list = list " " $0
      if (/]/) { check(list); collecting = 0 }
      next
    }
    /does not depend on any axioms/ { count++ }
    END { if (bad || collecting) exit 1; print count + 0 }
  '
}

check_freezes() {
  local revision output
  local -a new_sources
  local -a files
  for revision in d01c91e15 811eaf101 7c51cc2a4 247cfbd5f 6469d5bbb; do
    mapfile -t files < <(git -C .. diff-tree --no-commit-id --name-only -r "$revision" -- lean notes/design)
    test "${#files[@]}" -gt 0
    output=$(git -C .. log --format='%h' "$revision..HEAD" -- "${files[@]}")
    test -z "$output"
    printf 'Frozen Lean and design paths intact %s (%s)\n' "$revision" "${#files[@]}"
  done
  # Across the audited interval all pre-existing relevant source paths were
  # unchanged. The three top-level aggregates live outside this path set.
  test -z "$(git -C .. diff --name-only --diff-filter=DMRT "$baseline" "$published" -- "${paths[@]}")"
  mapfile -t new_sources < <(
    git -C .. diff --name-only --diff-filter=A "$baseline" "$published" -- lean/Yulang lean/Audit |
      awk '/\.lean$/ { sub(/^lean\//, ""); print }'
  )
  if rg -n '\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s' "${new_sources[@]}"; then
    return 1
  else
    test "$?" -eq 1
  fi
  printf 'Checked %s added Lean sources for forbidden proof forms\n' "${#new_sources[@]}"
}

audit() {
  local file output count expected
  lake --version
  check_freezes
  for file in "${audits[@]}"; do
    output=$(lake env lean "${strict[@]}" "$file") || { printf '%s\n' "$output"; return 1; }
    count=$(verify_axioms <<<"$output")
    expected=$(awk '/^#print axioms / {n++} END {print n+0}' "$file")
    test "$count" -eq "$expected"
    printf 'PASS %s (%s axiom queries)\n' "$file" "$count"
  done
}

run_probes() {
  local output data
  output=$(lake env lean "${strict[@]}" --run "${probes[0]}" --support \
    'let id' field 'record choice' variant echo 'echo, unit callee' \
    'send grounded to bool | int' 'send grounded to bool' one strip strip2 \
    'branch projections' 'raw payload and resumption' 'duplicate record label') ||
    { printf '%s\n' "$output"; return 1; }
  data=$(verify_axioms <<<"$output")
  test "$data" -eq 6
  printf '%s\n' "$output"

  output=$(lake env lean "${strict[@]}" "${probes[1]}") || { printf '%s\n' "$output"; return 1; }
  data=$(verify_axioms <<<"$output")
  test "$data" -eq 4
  printf '%s\n' "$output"
}

case ${2:-all} in
  prepare) prepare ;;
  audit) audit ;;
  probes) run_probes ;;
  all) prepare; audit; run_probes ;;
  *) printf 'Unknown replay phase %s\n' "$2" >&2; exit 2 ;;
esac
