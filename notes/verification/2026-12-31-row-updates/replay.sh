#!/usr/bin/env bash
# From the repository root, with a new output directory and one Linux CPU.
set -euo pipefail
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
here=$(realpath "$(dirname "$0")")
prev=$here/../2026-12-30-map-and-text
cpu=${2:-6}
base=5e2ab3dc03
impl=727e1790aa
mkdir "${1:?new output directory}"
out=$(realpath "$1")
df -h "$out"
d=$(mktemp -d "$out/work.XXXXXXXX")
cleanup() {
    if [[ $d == "$out"/work.* && ! -L $d ]]; then rm -r -- "$d"; fi
    df -h "$out"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

python3 -B "$here/cases.py" "$d"
python3 -B "$here/../2026-12-30-range-structure-updates/cases.py" "$d/boundary"
prior=$here/../2026-12-31-call-windows
mkdir "$d/control"
cp "$prior"/daily/*.yu "$here"/../2026-12-30-ssa-callbacks/daily/{bank,log,wordcount}.yu "$d/control/"
link=notes/verification/2026-12-29-word-counts/link.sh
export CARGO_TARGET_DIR="$d/target"
bin=$CARGO_TARGET_DIR/release
for mode in base jit; do
    src=$d/src-$mode
    mkdir "$src"
    git archive "$base" | tar xf - -C "$src"
    if [[ $mode == jit ]]; then
        git diff --binary "$impl~4" "$impl" -- crates/yu-core/src |
            git -C "$src" apply --no-index
        cargo clean --release --locked -p yu-core --manifest-path "$src/Cargo.toml"
    fi
    cargo build --release --locked -j4 --manifest-path "$src/Cargo.toml" \
        -p yu-core --features syntax,pdf,jit --lib >"$out/build-$mode.log" 2>&1
    bash "$prev/link.sh" "$bin" "$d/run-$mode"
    if [[ $(uname -m) == x86_64 ]] && command -v objdump >/dev/null; then
        bash "$here/code.sh" "$d/run-$mode" >"$out/code-$mode.txt" || echo "No separate interpreter symbol" >&2
    fi
    bash "$link" notes/verification/2026-12-30-indexed-sums/check.rs "$bin" "$d/check-$mode"
    bash "$link" "$here/path.rs" "$bin" "$d/path-$mode"
    for kind in boundary cases; do
        "$d/check-$mode" "$d/$kind"/*.yu >"$out/$kind-$mode.tsv"
    done
    "$d/path-$mode" "$d"/cases/*.yu >"$out/path-$mode.tsv"
    "$d/check-$mode" "$here/leave.yu" >"$out/leave-$mode.tsv"
    "$d/check-$mode" "$here/resume.yu" >"$out/resume-$mode.tsv"
    "$d/path-$mode" "$here/leave.yu" >"$out/exit-$mode.tsv"
done
for kind in boundary cases; do
    cmp <(cut -f1,7 "$out/$kind-base.tsv") <(cut -f1,7 "$out/$kind-jit.tsv")
    cut -f1,7 "$out/$kind-jit.tsv" >"$out/$kind.tsv"
done
cmp <(cut -f1,2,4 "$out/path-base.tsv") <(cut -f1,2,4 "$out/path-jit.tsv")
cmp <(cut -f1,7 "$out/leave-base.tsv") <(cut -f1,7 "$out/leave-jit.tsv")
cmp <(cut -f1,7 "$out/resume-base.tsv") <(cut -f1,7 "$out/resume-jit.tsv")
cmp <(cut -f1,2,4 "$out/exit-base.tsv") <(cut -f1,2,4 "$out/exit-jit.tsv")
echo 'engine,case,session,round,ns' > "$out/peers.csv"
for s in 0 1 2; do
    taskset -c "$cpu" python3 -B "$prior/peers.py" "$s" >> "$out/peers.csv"
    taskset -c "$cpu" node "$prior/peers.cjs" "$s" >> "$out/peers.csv"
done
python3 -B "$prior/peers.py" "$out/peers.csv" > "$out/peers.txt"
for suite in main daily series; do
    script=$here/../2026-12-31-recursive-code/measure.py
    if [[ $suite == series ]]; then script=$here/series.py; fi
    taskset -c "$cpu" python3 -B "$script" "$d" "$suite" >"$out/$suite.csv"
    python3 -B "$script" "$out/$suite.csv" >"$out/$suite.txt"
done
for suite in repeat follow; do
    script=$here/series.py
    if [[ $suite == follow ]]; then script=$here/follow.py; fi
    taskset -c "$cpu" python3 -B "$script" "$d" >"$out/$suite.csv"
    python3 -B "$script" "$out/$suite.csv" >"$out/$suite.txt"
done
