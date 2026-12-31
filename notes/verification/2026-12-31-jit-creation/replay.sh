#!/usr/bin/env bash
# From the repository root with a new output directory and a Linux CPU.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
here=$(realpath "$(dirname "$0")")
notes=$here/..
cpu=${2:-6}
base=d76f82e6b3
impl=112068b23c
mkdir "${1:?new directory}"
out=$(realpath "$1")
df -h "$out"
d=$(mktemp -d "$out/work.XXXXXXXX")
cleanup() {
    if [[ $d == "$out"/work.* && ! -L $d ]]; then rm -r -- "$d"; fi
    df -h "$out"
}
trap cleanup EXIT
trap 'exit 1' INT TERM HUP
export CARGO_TARGET_DIR=$d/target
bin=$CARGO_TARGET_DIR/release
link=$notes/2026-12-29-word-counts/link.sh
rows=$notes/2026-12-31-row-updates
drivers=$notes/2026-12-30-map-and-text

mkdir "$d/control"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$rows/cases.py" "$d"
python3 -B "$notes/2026-12-31-recursive-callbacks/cases.py" "$d/walk"
python3 -B "$here/inputs.py" "$d"
python3 -B "$here/guards.py" "$d/guards"

measure() {
    local name=$1
    shift
    /usr/bin/time -o "$out/meter.tsv" -a -f "$name\t%e\t%x" timeout 120 taskset -c "$cpu" "$@"
}

for mode in probe base jit; do
    src=$d/src-$mode
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    args=(--release --locked -j4 -p yu-core --features syntax,pdf,jit --lib --manifest-path "$src/Cargo.toml")
    if [[ $mode == probe ]]; then
        python3 -B "$here/instrument.py" "$src"
        cargo rustc "${args[@]}" -- -Copt-level=0 -Ccodegen-units=128 >"$out/build-$mode.log" 2>&1
        bash "$drivers/link.sh" "$bin" "$d/run-probe"
        (
            cd "$d/control"
            { echo bank; printf 'run\n%.0s' {1..9}; echo end; } |
                measure probe "$d/run-probe" >"$out/probe.out" 2>"$out/probe.txt"
            test "$(grep -c 5170300 "$out/probe.out")" -eq 9
            cmp full.bin ends.bin
            mv input.clif "$out/"
            rm -- full.bin ends.bin
        )
        rm -- "$d/run-probe"
    else
        if [[ $mode == jit ]]; then
            git diff --binary "$impl~2" "$impl" -- crates/yu-core/src | git -C "$src" apply --no-index
        fi
        cargo build "${args[@]}" >"$out/build-$mode.log" 2>&1
        bash "$drivers/link.sh" "$bin" "$d/run-$mode"
        bash "$link" "$here/builds.rs" "$bin" "$d/builds-$mode"
        bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$d/check-$mode"
        bash "$link" "$rows/path.rs" "$bin" "$d/path-$mode"
        "$d/check-$mode" "$d/guards/"*.yu "$d/walk/compare/"*.yu "$rows"/{leave,resume}.yu >"$out/check-$mode.tsv"
        "$d/path-$mode" "$d/guards/"*{min,nonzero,variable}.yu "$rows/leave.yu" >"$out/steps-$mode.tsv"
        if [[ $mode == jit ]]; then
            bash "$here/release.sh" "$bin" "$d/release" >"$out/release.log"
            bash "$link" "$here/observe.rs" "$bin" "$d/observe"
            "$d/observe" "$d/guards/"*{min,nonzero,variable}.yu >"$out/observe.tsv"
        fi
    fi
    cargo clean --release --locked -p yu-core --manifest-path "$src/Cargo.toml"
done
cut -f1,7 "$out/check-base.tsv" >"$out/check.tsv"
cut -f1,7 "$out/check-jit.tsv" | cmp - "$out/check.tsv"
cmp "$out/steps-base.tsv" "$out/steps-jit.tsv"
for suite in series builds daily; do
    case "$suite" in
        series) script=$rows/series.py ;;
        builds) script=$here/builds.py ;;
        daily) script=$notes/2026-12-31-recursive-code/measure.py ;;
    esac
    measure "$suite" python3 -B "$script" "$d" "$suite" >"$out/$suite.csv"
    python3 -B "$script" "$out/$suite.csv" >"$out/$suite.txt"
done
measure repeat python3 -B "$rows/series.py" "$d" >"$out/repeat.csv"
python3 -B "$rows/series.py" "$out/repeat.csv" >"$out/repeat.txt"
for i in 0 1 2; do
    measure "follow-$i" python3 -B "$here/follow.py" "$d" "$i" >"$out/follow-$i.csv"
    python3 -B "$here/follow.py" "$out/follow-$i.csv" "$i" >"$out/follow-$i.txt"
done
python3 -B "$here/summary.py" "$out" >"$out/summary.txt"
if command -v valgrind >/dev/null && command -v callgrind_annotate >/dev/null; then
    bash "$here/log.sh" "$d" "$out"
    python3 -B "$here/log_counts.py" "$d" >"$out/log.tsv"
fi
