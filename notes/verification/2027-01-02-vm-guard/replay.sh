#!/usr/bin/env bash
# From repository root on Linux. The destination must not exist.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
mkdir -- "${1:?new output directory}"
out=$(realpath "$1")
d=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 CPU=${CPU:-8}
export CARGO_INCREMENTAL=0 GIT_CEILING_DIRECTORIES="$d"
unset LONG_CASES RESTART YUAMI_BUILD_PROFILE YUAMI_STANDARD_HEADERS YUMARK_BODY_FONTS YUMARK_FONTS
unset YUAMI_CACHE YULANG_CACHE CARGO_PROFILE_RELEASE_DEBUG CFLAGS RUSTFLAGS
ulimit -c 0
ulimit -s 65536
case ${VARIANT:-inline} in
    initial|inline|bit) ;;
    *) echo "unknown VARIANT" >&2; exit 1 ;;
esac
base=d93a94e059fc60efcc03b3b9a63f586e6f19fdd5
variant=${VARIANT:-inline}
patch="$here/inline.patch"
if [[ "$variant" == bit ]];then patch="$here/bit/change.patch";fi
for tree in old new probe; do
    mkdir "$d/$tree"
    git archive "$base" | tar xf - -C "$d/$tree"
done
git -C "$d/new" apply "$patch"
if [[ "$variant" == initial ]];then
    git -C "$d/new" apply "$here/initial/change.patch"
fi
v=notes/verification
lit="$v/2027-01-02-literal-layout"
reduction="$v/2027-01-02-print-reduction"
last="$v/2027-01-01-vm-literals"
reads="$v/2027-01-02-selection-reads"
prev="$v/2027-01-02-print-initializers"
dispatch="$v/2027-01-02-vm-scalar-dispatch"
reload="$v/2027-01-02-print-reload"
prior="$v/2027-01-02-print-transfers"
cd "$d/old"
python3 -B "$v/2027-01-02-print-dispatch/worker.py" "$d/old"
node web/playground/scripts/yumark-fonts.mjs "$d/fonts" > "$out/fonts.log" 2>&1
if [[ -f "$d/fonts/STIXTwoMath-Regular.otf" ]]; then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d"; fi
test "$(find "$d/fonts" -name '*.otf' | wc -l)" -eq 8
mkdir "$d/input"
python3 -B - "$d/input" <<'PY'
from pathlib import Path
from runpy import run_path
import sys
run_path("notes/verification/2026-12-30-typesetting-costs/pages.py")["sources"](Path(sys.argv[1]))
PY
for version in before after; do
    src=old
    export CARGO_TARGET_DIR="$d/build" CARGO_BUILD_JOBS=7
    if [[ "$version" == after ]]; then
        src=new
        export CARGO_TARGET_DIR="$d/release-new" CARGO_BUILD_JOBS=5
    fi
    (
        cd "$d/$src"
        YUAMI_STANDARD_HEADERS="$d/$version.headers" bash scripts/release/build-checked.sh --bin yulang
        cp "$CARGO_TARGET_DIR/release/yuami" "$d/$version"
        bash "$d/old/$last/link.sh" "$CARGO_TARGET_DIR/release" "$d/worker-$version"
    ) > "$out/$version.log" 2>&1
    vm=crates/yu-core/src/recursive/branch/vm
    for path in "$vm.rs" "$vm"/{select,choices,handlers}.rs; do
        cp "$d/$src/$path" "$d/probe/$path"
    done
    bash "$here/trace.sh" "$d" "access-$version"
    sed 's/dwarf,8192/dwarf,256/' "$prev/profile.py" | timeout 90 python3 -B - "$d" "$version" > "$out/profile-$version.log"
    sed "s/timeout 48/timeout 105/;s/--branch-sim=no/--branch-sim=yes/" "$prev/instructions.sh" | bash -s -- "$d" "$version"
    bash "$dispatch/calls.sh" "$d" "$version"
done
python3 -B "$here/edges.py" "$d" "$out" "$variant"
ln -s before.headers "$d/standard.headers"
python3 -B "$reduction/sizes.py" "$d" "$out" > "$out/sizes.csv"
python3 -B "$v/2027-01-02-bundled-print/records.py" "$d" > "$out/records.csv"
python3 -B "$prev/decode.py" "$d" before after > "$out/cpu.csv"
python3 -B "$dispatch/counts.py" "$d" before after > "$out/counts.csv"
python3 -B "$dispatch/edges.py" "$d" before after > "$out/edges.csv"
bash "$reduction/locality.sh" "$d" before after
python3 -B "$reduction/locality.py" "$d" before after > "$out/locality.csv"
python3 -B "$here/writes.py" "$d" > "$out/writes.csv"
python3 -B "$here/costs.py" "$d" > "$out/costs.csv"
if [[ "$variant" == initial ]];then
    bash "$prior/times.sh" "$d" "$out" pilot
    for start in before after;do
        end=before
        if [[ "$start" == before ]];then end=after;fi
        sed '/^    with ExitStack() as stack:/i\    if case not in ("math","paper"): continue
            s/range(trials + 1)/range(49)/' "$reads/process.py" |
            timeout 95 taskset -c "$CPU" python3 -B - "$d" "$start" "$end" > "$out/from-$start.csv"
        test "$(wc -l < "$out/from-$start.csv")" -eq 197
    done
elif [[ "$variant" == bit ]];then
    bash "$prior/times.sh" "$d" "$out" pilot
    bash "$here/bit/times.sh" "$d" "$out"
else
    bash "$lit/pair.sh" "$d" "$out"
    CPU=18 bash "$v/2027-01-02-integer-selections/dispatch.sh" "$d"
    python3 -B "$v/2027-01-02-integer-selections/dispatch.py" "$d" > "$out/dispatch.csv"
    bash "$prior/times.sh" "$d" "$out" pilot
    timeout 60 taskset -c "$CPU" python3 -B "$v/2027-01-02-integer-operands/tables.py" "$d" > "$out/tables.csv"
    bash "$reduction/extend.sh" "$d" "$out"
    bash "$reduction/repeat.sh" "$d" "$out"
    python3 -B "$reduction/repeat.py" "$out"
    for first in before after; do
        other=before
        if [[ "$first" == before ]]; then other=after; fi
        sed '/^for name, (source, n) in cases(d).items():/a\    if name not in ("fit", "effects", "moments"): continue' "$d/old/$last/bench.py" |
            timeout 40 taskset -c "$CPU" python3 -B - "$d" 64 "$first" "$other" > "$out/short-$first.csv"
    done
    sed -e 's/if tag == "repeat":/if tag == "startup":/' -e 's/for trial in range(6):/for trial in range(4):/' \
        -e 's/for case in \["paper", "math"\]:/for case in ["math"]:/' \
        -e 's/\["before", "after", "typst"\]/["after", "before"]/' \
        -e 's/"rss_kib"\]/"rss_kib", "major", "minor", "switches", "sys_ns"]/' \
        -e 's/usage.ru_maxrss\]/usage.ru_maxrss, usage.ru_majflt, usage.ru_minflt, usage.ru_nivcsw, round(1e9*usage.ru_stime)]/' \
        "$v/2027-01-02-bundled-print/measure.py" |
        timeout 40 python3 -B - "$d" time startup > "$out/startup.csv"
fi
python3 -B "$reduction/cases.py" "$d" before after > "$out/reduction.tsv"
python3 -B "$prior/cases.py" "$d" before after > "$out/math.tsv"
mkdir "$d/complete"
cp "$d/fonts"/*.otf "$d/complete/"
for name in lmsans10-bold lmsans{8,9,10,12,17}-regular lmroman{9,12,17}-regular lmroman12-bold; do
    cp "$(kpsewhich "$name.otf")" "$d/complete/"
done
python3 -B "$reduction/anchors.py" "$d" before after > "$out/positions.tsv"
bash "$reads/outputs.sh" "$d" "$out"
python3 -B "$reload/accents.py" "$d" before after > "$out/accents.tsv"
sed 's|dir="$d/build/release"|dir="$d/release-new/release"|' "$reload/live.sh" | bash -s -- "$d"
(cd "$d/new"; bash "$v/2027-01-01-print-restore/check-bundled.sh" "$CARGO_TARGET_DIR" "$d"; "$d/article-tests" --test-threads=1)
if [[ "$variant" == initial ]];then
    python3 -B "$here/initial/results.py" "$out"
elif [[ "$variant" == bit ]];then
    bash "$here/bit/check.sh" "$out" "$d"
else
    bash "$here/check.sh" "$out" "$d"
fi
