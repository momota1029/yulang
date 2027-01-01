#!/usr/bin/env bash
# Rebuild the exact measured trees without touching the current index.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=bd460f932abbb4aabe9272fedc713a5ffc9be0a0
all=fee87aef5751af3cb738447f034b77d618f8a8d6
blocks=a3a8205f34e9a29b653de65a6764aff45205e755
case ${1:?side} in
    before) exec git archive "$base" ;;
    all|blocks) ;;
    *) exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
export GIT_INDEX_FILE="$tmp/index"
git read-tree "$base"
git apply --cached --unidiff-zero "$here/all.patch"
test "$(git write-tree)" = "$all"
if [[ $1 == blocks ]]; then
    git apply --cached --unidiff-zero "$here/blocks.patch"
    test "$(git write-tree)" = "$blocks"
fi
git archive "${!1}"
