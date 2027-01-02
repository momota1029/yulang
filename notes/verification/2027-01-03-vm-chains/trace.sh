#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out="$d/${2:-access}"
if [[ ${VARIANT:-guard} == assignment ]]; then here="$here/target"; fi
python3 -B "$here/probe.py" "$d/probe"
export CARGO_TARGET_DIR="$d/dev" CARGO_PROFILE_DEV_DEBUG=0 GIT_CEILING_DIRECTORIES="$d"
unset YUAMI_STANDARD_HEADERS
cd "$d/probe"
timeout 760 cargo build --locked -j4 -p yu-core --features syntax,pdf --bin yuami > "$d/probe.log" 2>&1
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
mkdir "$out"
for name in math paper rows fit tiers;do
    export TRACE_STEPS="$out/$name.trace"
    case $name in
        paper|math) cd "$d/input/$name";args=(article.yu -o "$out/$name.pdf");;
        rows) args=(run --depth 65536 notes/verification/2027-01-01-vm-literals/rows.yu);;
        fit) args=(run --depth 65536 examples/22_variable_fit.yu);;
        tiers) args=(run --depth 65536 notes/verification/2027-01-02-integer-operands/tiers.yu);;
    esac
    timeout 195 taskset -c "${CPU:-8}" "$CARGO_TARGET_DIR/debug/yuami" "${args[@]}" > "$out/$name.out"
    cd "$d/probe"
    wc -c "$out/$name.pc"
done
