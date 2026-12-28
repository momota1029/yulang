# Construct print input variants on the same VM and standard library.
set -euo pipefail
n=$(realpath notes/verification/2026-12-28-print-fields)
v=${1:?variant}
dest=${2:?new directory}
case "$v" in
    before) ;;
    decimal) last=a75d662693 ;;
    packed) last=47c2ccbc93 ;;
    native) last=4a85b5ed0e ;;
    lazy) last=2b8db7cc18 ;;
    *) exit 2 ;;
esac
bash "$n/../2026-12-28-vm-operands/source.sh" pair "$dest"
if [[ $v != before ]]; then
    git diff --binary a75d662693^ "$last" -- crates/yu-core/{src,examples/math_pdf} |
        git -C "$dest" apply --no-index
fi
