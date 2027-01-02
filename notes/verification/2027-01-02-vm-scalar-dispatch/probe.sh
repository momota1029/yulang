#!/usr/bin/env bash
# From the repository root, with fonts and article sources already present.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
mkdir "$d/probe"
git archive 8b65d1f036003c5e482cf36bf3c95b78dff77fb1 | tar xf - -C "$d/probe"
python3 -B "$here/probe.py" "$d/probe"
export CARGO_TARGET_DIR="$d/dev"
export CARGO_PROFILE_DEV_DEBUG=0 RUST_MIN_STACK=67108864 GIT_CEILING_DIRECTORIES="$d"
unset YUAMI_STANDARD_HEADERS
cd "$d/probe"
timeout 760 cargo build --locked -j3 -p yu-core --features syntax,pdf --bin yuami >"$d/probe.log" 2>&1
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
bin="$CARGO_TARGET_DIR/debug/yuami"
for name in math paper rows fit; do
    export TRACE_STEPS="$d/$name.trace"
    case $name in
        math|paper)
            (cd "$d/input/$name"; time timeout 100 taskset -c "${CPU:-8}" "$bin" article.yu -o "$d/$name-count.pdf")
            ;;
        rows) time timeout 70 taskset -c "${CPU:-8}" "$bin" run --depth 65536 notes/verification/2027-01-01-vm-literals/rows.yu > "$d/$name.out";;
        fit) time timeout 70 taskset -c "${CPU:-8}" "$bin" run --depth 65536 examples/22_variable_fit.yu > "$d/$name.out";;
    esac
    wc -l "$TRACE_STEPS"
done
