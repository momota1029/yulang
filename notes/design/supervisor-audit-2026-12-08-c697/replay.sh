#!/usr/bin/env bash
set -euo pipefail

probe_dir=$(dirname "$(realpath "$0")")
dots=$(realpath "${1:?Usage: bash replay.sh DOT_WORKTREE [prepare|audit|probes|all]}")
cd "$dots/lean"
export LEAN_NUM_THREADS=1
strict=(-j 1 --trust=0 -DwarningAsError=true)
c695=075bb027d
c696=78f552583
c697=7b91faa537e6d851f2e7e62a7c77a14d87997d69
audits=(Audit/I145C696*.lean AuditI145C697[A-J].lean)
modules=(Yulang/I145*C69[67].lean)
probes=("$probe_dir/Probes.lean")

check_sources() {
  local changed
  test "$(git -C "$dots" rev-parse HEAD)" = "$c697"
  test -z "$(git -C "$dots" status --porcelain --untracked-files=no -- lean spec)"
  test -z "$(git -C "$dots" diff --name-only --diff-filter=DMRT "$c697" HEAD -- lean spec)"
  changed=$(git -C "$dots" diff --name-only --diff-filter=DMRT "$c695" "$c697" -- lean spec)
  test "$changed" = lean/Yulang.lean
  git -C "$dots" diff --no-color --unified=0 "$c695" "$c697" -- lean/Yulang.lean |
    awk '/^[-]/ && !/^--- / { bad = 1 }
         /^[+]/ && !/^\+$/ && !/^\+\+\+ / && !/^\+import Yulang\.I145/ { bad = 1 }
         END { exit bad }'
  printf 'Existing Lean and spec sources intact (Yulang.lean only adds imports)\n'

  local -a new_sources
  mapfile -t new_sources < <(
    git -C "$dots" diff --name-only --diff-filter=A "$c695" "$c697" -- lean |
      awk '/\.lean$/ { sub(/^lean\//, ""); print }'
  )
  test "${#new_sources[@]}" -eq 86
  if rg -n '\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s' "${new_sources[@]}" "${probes[@]}"; then
    return 1
  else
    test "$?" -eq 1
  fi
  printf 'Checked %s added Lean sources and the independent probe for forbidden proof forms\n' "${#new_sources[@]}"
  for revision in "$c696" "$c697"; do
    git -C "$dots" rev-parse "$revision"
  done
}

prepare() {
  local -a targets
  mapfile -t targets < <(
    {
      awk '$1 == "import" && $2 ~ /^Yulang\./ {print "+" $2 ":olean"}' "${audits[@]}" "${probes[@]}"
      printf '%s\n' "${modules[@]}" | awk '{ sub(/\.lean$/, ""); sub(/\//, "."); print "+" $0 ":olean" }'
    } | sort -u
  )
  lake --no-ansi build --wfail "${targets[@]}"
}

verify_axioms() {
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

replay() {
  local file output count expected guards
  lake env lean --version
  for file in "$@"; do
    output=$(lake env lean "${strict[@]}" "$file") || { printf '%s\n' "$output"; return 1; }
    count=$(verify_axioms <<<"$output")
    expected=$(awk '/^#print axioms / {n++} END {print n+0}' "$file")
    test "$count" -eq "$expected"
    guards=$(awk '/^#guard([[:space:]]|_)/ {n++} END {print n+0}' "$file")
    printf 'PASS %s (%s axiom queries, %s guards)\n' "${file##*/}" "$count" "$guards"
  done
}

replay_guards() {
  local file
  local -a guard_modules=()
  for file in "${modules[@]}"; do
    if awk '/^#guard([[:space:]]|_)/ { found = 1 } END { exit !found }' "$file"; then
      guard_modules+=("$file")
    fi
  done
  replay "${guard_modules[@]}"
}

case ${2:-all} in
  prepare) prepare ;;
  audit) check_sources; replay "${audits[@]}"; replay_guards ;;
  probes) replay "${probes[@]}" ;;
  all) check_sources; prepare; replay "${audits[@]}" "${probes[@]}"; replay_guards ;;
  *) exit 2 ;;
esac
