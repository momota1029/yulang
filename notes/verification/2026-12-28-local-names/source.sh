# Reconstruct the selected code on top of the same measured libraries.
set -euo pipefail
e=$(realpath notes/verification/2026-12-28-local-names)
v=${1:?variant}
dest=${2:?new directory}
case "$v" in
    before|trace|bounded|labels) ;;
    *) exit 2 ;;
esac
bash "$e/../2026-12-28-vm-operands/source.sh" pair "$dest"
case "$v" in
    before) exit 0 ;;
    trace) (cd "$dest" && python3 -B "$e/trace.py"); exit 0 ;;
    bounded) last=2e08b5d0ca ;;
    labels) last=f8995f778b ;;
esac
git diff --binary 2e08b5d0ca^ "$last" -- Cargo.lock crates/yu-core/{Cargo.toml,src} |
    git -C "$dest" apply --no-index
