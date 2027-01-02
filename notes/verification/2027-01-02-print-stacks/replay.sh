#!/usr/bin/env bash
# Run from the repository root on Linux x86-64 with perf available.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
mkdir -- "${1:?unused output directory}"
out=$(realpath "$1")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$d/src"
git archive 73b18eea7ccdd222b008e4a15ec685ddf4eb66f7 | tar xf - -C "$d/src"
export GIT_CEILING_DIRECTORIES="$d"
export CARGO_TARGET_DIR="$d/build" CARGO_BUILD_JOBS=7 RUSTFLAGS="-Cforce-frame-pointers=yes"
export CFLAGS="-fno-omit-frame-pointer" CARGO_PROFILE_RELEASE_DEBUG=line-tables-only
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset YUAMI_BUILD_PROFILE YUAMI_STANDARD_HEADERS YUMARK_FONTS YUMARK_BODY_FONTS
ulimit -c 0
ulimit -s 65536
last=notes/verification/2027-01-01-vm-literals
cd "$d/src"
timeout 990 cargo build -j7 --release --locked -p yu-core --features syntax,pdf --bin yuami
cp "$CARGO_TARGET_DIR/release/yuami" "$d/yuami"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts" >"$d/fonts.log" 2>&1
if [[ -e "$d/fonts/STIXTwoMath-Regular.otf" ]];then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d";fi
test "$(find "$d/fonts" -name '*.otf'|wc -l)" -eq 8
python3 -B notes/verification/2027-01-01-source-and-print/inputs.py "$d/input"
wc -c "$d/input"/{paper,math}/article.yu
python3 -B "$here/gate.py" "$last"
rustfmt --edition 2024 --config skip_children=true "$last/worker.rs"
bash "$last/link.sh" "$CARGO_TARGET_DIR/release" "$d/worker"
timeout 165 python3 -B "$here/record.py" "$d" "$out"
timeout 260 python3 -B "$here/decode.py" "$d"
python3 -B "$here/report.py" "$d" "$out"
python3 -B "$here/chart.py" "$out"
python3 -B "$here/viewer.py" "$d" "$out"

# Separately count compiler decisions. No timings use this executable.
python3 -B "$here/trace.py" "$d/src"
timeout 820 cargo build --release -j7 --locked -p yu-core --features syntax,pdf --bin yuami
unset YUAMI_CACHE YULANG_CACHE
export YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
for case in math paper; do
    (
        cd "$d/input/$case"
        export XDG_CACHE_HOME="$d/trace-$case"
        mkdir -m700 "$XDG_CACHE_HOME"
        timeout 30 taskset -c "${CPU:-10}" "$d/build/release/yuami" article.yu -o trace.pdf 2>"$d/$case.trace"
        cmp trace.pdf article.pdf
    )
done
python3 -B "$here/tally.py" "$d" "$out"
