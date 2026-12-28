# Reuse the lexical table experiment, with an isolated prelude change.
set -euo pipefail
e=$(realpath notes/verification/2026-12-28-prelude-restore)
v=${1:?variant}
dest=${2:?new directory}
case "$v" in before|dense) ;; *) exit 2 ;; esac
bash "$e/../2026-12-28-local-names/source.sh" labels "$dest"
if [[ $v == dense ]]; then
    git diff --binary c68cbe0c8b^ c68cbe0c8b -- crates/yu-core/{build,src} |
        git -C "$dest" apply --no-index
fi
