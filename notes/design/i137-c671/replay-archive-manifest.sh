#!/usr/bin/env bash
set -euo pipefail
# Published work, archived Git checkout, authenticated supplemental files, Lean compiler, empty output, target build search path (may be empty).
[[ $# = 6 ]]
repo=$(realpath "$1")
gitrepo=$(realpath "$2")
extras=$(realpath "$3")
lean=$(realpath "$4")
mkdir -p "$5" "$6"
out=$(realpath "$5"); objects=$(realpath "$6")
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
here="$repo/notes/design/i137-c671"
pin=e6bdab26ea1c7767eaadc4b89bbf67018ae19705
test "$(git -C "$gitrepo" rev-parse "$pin^{tree}")" = 8b1ddfc35817b417fb17fca7fd18abc8cc2835e5
cd "$out"
python3 "$here/capture-c651-archive.py" "$gitrepo" "$pin" archive Yulang.GeneralDeclarativeI65I74SurfaceA2I136Goal651 --supplement "$extras"
test ! -s unavailable.sha
test "$(sha256sum archive/closure.sha | cut -d' ' -f1)" = fb0d00758acbb0257bf0a098de5be6602a97587ff09a51460c3a9472e0ea2b59
test "$(sha256sum archive/deps.json | cut -d' ' -f1)" = 1257b2462e060ed9b1e3d9c36f4a0b881f6e6b22069501f9662450d96ac28137
test "$(wc -l < archive/closure.sha)" = 4708
echo 'PASS complete old source closure by pinned Git blob, independent of the current worktree'
python3 "$here/check-archive-import-graph.py" archive "$objects" "$lean"
echo 'C671 exact archive source manifest PASS: 4708 source blobs and Lean header comparisons; this is source preflight, not runtime evidence'
