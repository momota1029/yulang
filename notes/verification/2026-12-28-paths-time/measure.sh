# Run from the repo root on Linux. Output and cargo artifacts stay in a new directory.
set -euo pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-28-paths-time)
W=$(mktemp -d)
echo "output $W"
export CARGO_TARGET_DIR="$W/target" YULANG_CACHE=off YUMARK_FONTS="$W/fonts" LC_ALL=C.UTF-8
unset MIMALLOC_PURGE_DELAY MIMALLOC_ALLOW_THP
mkdir "$YUMARK_FONTS"
for font in latinmodern-math.otf HaranoAjiMincho-Regular.otf HaranoAjiGothic-Medium.otf; do
    file=$(kpsewhich "$font")
    test -f "$file"
    ln -s "$file" "$YUMARK_FONTS/$font"
done
git worktree add --detach "$W/before" 2ea1032779f7163bcc6e28dd331d7c320242c3b6
git worktree add --detach "$W/after" f0af2c6f30494e53bc0e60bd528e0afecff931b9
build=(--locked --offline -j 6 --release -p yu-core --features syntax,pdf --example math_pdf)
for v in before after; do
    (
        cd "$W/$v"
        if [[ $v == after ]]; then cargo clean --release --offline -p yu-core; fi
        cargo build "${build[@]}"
        cp "$CARGO_TARGET_DIR/release/examples/math_pdf" "$W/$v-pdf"
    )
done

# Check the hint on the regular executable. These traces are never timed as samples.
(
    cd "$W/before"
    for mode in default no_thp; do
        opts=(-E MIMALLOC_VERBOSE=1)
        if [[ $mode == no_thp ]]; then opts+=(-E MIMALLOC_ALLOW_THP=0); fi
        taskset -c 8 strace -qq -e trace=madvise,prctl -o "$W/trace-$mode.txt" "${opts[@]}" \
            "$W/before-pdf" --timings --flow examples/yumark_paths/main.yu "$W/$mode.pdf" \
            2> "$W/trace-$mode.log"
    done
    cmp "$W/default.pdf" "$W/no_thp.pdf"
)

instrument() (
    local v=$1 kind=$2
    cd "$W/$v"
    test -z "$(git status --porcelain)"
    python3 -B "$d/attach.py"
    git diff -- crates/yu-core/examples/math_pdf/timing.rs > "$W/$v-$kind.patch"
    trap 'git apply -R "$W/$v-$kind.patch"' EXIT
    cargo rustc "${build[@]}" -- -Clink-arg="$W/$kind.o" -Clink-arg=-Wl,--wrap=madvise
    cp "$CARGO_TARGET_DIR/release/examples/math_pdf" "$W/$v-$kind"
)

cc_flags=(-std=c11 -O2 -Wall -Wextra -Werror -fPIC)
cc "${cc_flags[@]}" -c "$d/probe.c" -o "$W/probe.o"
instrument after probe
(cd "$W/before" && cargo clean --release --offline -p yu-core)
instrument before probe

measure() {
    local experiment=$1 left=$2
    date -Is > "$W/$experiment.date"
    {
        grep -E '^(MemTotal|MemAvailable|SwapTotal|SwapFree):' /proc/meminfo
        cat /proc/buddyinfo /proc/loadavg /proc/pressure/{cpu,memory,io}
    } > "$W/$experiment.env"
    /usr/bin/time -f %e -o "$W/$experiment.time" timeout "$left" taskset -c 8 \
        python3 -B "$d/measure.py" "$W" "$experiment" > "$W/$experiment.jsonl"
    python3 -B "$d/record.py" "$W" "$experiment"
}

measure pilot 45
measure repeat 280
measure probe 250
measure holdout 200

cc "${cc_flags[@]}" -DPATHS_ARENA -c "$d/probe.c" -o "$W/arena.o"
instrument before arena
(cd "$W/after" && cargo clean --release --offline -p yu-core)
instrument after arena
measure check_arena 20
measure arena 180
git worktree remove "$W/after"
git worktree remove "$W/before"

cc "${cc_flags[@]}" "$d/faults.c" -o "$W/faults"
/usr/bin/time -f %e -o "$W/faults.time" timeout 60 taskset -c 8 "$W/faults" > "$W/faults.csv"

git worktree add --detach "$W/tip" 0d30510b7b787ffb558a957bbff84573a3620f1b
(
    cd "$W/tip"
    cargo clean --release --offline -p yu-core
    cargo build "${build[@]}"
    cp "$CARGO_TARGET_DIR/release/examples/math_pdf" "$W/tip-pdf"
)
/usr/bin/time -f %e -o "$W/faults-late.time" timeout 60 taskset -c 8 "$W/faults" > "$W/faults-late.csv"
(
    cd "$W/tip"
    taskset -c 8 "$W/tip-pdf" --timings --flow examples/yumark_paths/main.yu "$W/tip-reference.pdf"
)
measure tip 80
git worktree remove "$W/tip"
python3 -B "$d/summary.py" "$W"

for v in default tip-reference; do
    mutool show "$W/$v.pdf" outline > "$W/$v.outline"
    pdftotext -layout "$W/$v.pdf" "$W/$v.text"
    pdftoppm -r 144 "$W/$v.pdf" "$W/$v"
done
cmp "$W/default.text" "$W/tip-reference.text"
for n in 1 2; do cmp "$W/default-$n.ppm" "$W/tip-reference-$n.ppm"; done
