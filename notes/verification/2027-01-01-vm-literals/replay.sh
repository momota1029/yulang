#!/usr/bin/env bash
# From the repository root, with an unused output directory.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
mkdir -- "${1:?output directory}"
out=$(realpath "$1")
here=$(realpath "$(dirname "$0")")
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM
unset LONG_CASES RESTART YUAMI_STANDARD_HEADERS YUAMI_BUILD_PROFILE YUAMI_CACHE YULANG_CACHE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
base=7838b563f224422eea8e387f7c59868044c55e95
mkdir "$d/tree"
git archive "$base" | tar xf - -C "$d/tree"
cd "$d/tree"
export GIT_CEILING_DIRECTORIES="$d"
unset YUMARK_FONTS YUMARK_BODY_FONTS
node web/playground/scripts/yumark-fonts.mjs "$d/fonts"
if [[ -e "$d/fonts/STIXTwoMath-Regular.otf" ]];then mv "$d/fonts/STIXTwoMath-Regular.otf" "$d";fi
test "$(find "$d/fonts" -name '*.otf'|wc -l)" -eq 8
python3 -B "$here/../2027-01-01-source-and-print/inputs.py" "$d/input"
localdir=notes/verification/2027-01-01-vm-literals
mkdir "$localdir"
cp "$here"/{worker.rs,link.sh,rows.yu,bench.py,cli.py,restart.sh,count.py} "$localdir/"
export CARGO_TARGET_DIR="$d/build"
versions=(before bit)
if [[ ${TRIALS:-0} == 1 ]]; then versions=(before table dense direct bit shared); fi
for v in "${versions[@]}";do
    if [[ $v != before ]];then git apply --no-index --unidiff-zero "$here/$v.diff";fi
    cargo build -j4 --release --locked -p yu-core --features syntax,pdf --bin yuami
    cp "$d/build/release/yuami" "$d/$v"
    bash "$localdir/link.sh" "$d/build/release" "$d/worker-$v"
    if [[ $v != before ]];then git apply -R --no-index --unidiff-zero "$here/$v.diff";fi
done
if [[ ${TRIALS:-0} == 1 ]];then
    for v in table dense direct; do
        taskset -c 2 python3 -B "$localdir/bench.py" "$d" 3 before "$v" >"$out/$v.csv"
    done
    taskset -c 2 python3 -B "$localdir/bench.py" "$d" 24 before table dense direct >"$out/four.csv"
    taskset -c 2 python3 -B "$localdir/bench.py" "$d" 3 before bit >"$out/bit.csv"
    taskset -c 2 python3 -B "$localdir/bench.py" "$d" 32 before bit >"$out/repeat.csv"
fi
taskset -c 8 python3 -B "$localdir/bench.py" "$d" 64 before bit >"$out/secondary.csv"
taskset -c 8 python3 -B "$localdir/cli.py" "$d" cli 3 before bit >"$out/cli.csv"
if [[ ${TRIALS:-0} == 1 ]];then
    taskset -c 8 python3 -B "$localdir/bench.py" "$d" 3 before shared >"$out/shared.csv"
    taskset -c 8 python3 -B "$localdir/bench.py" "$d" 64 before shared >"$out/check.csv"
    LONG_CASES=1 taskset -c 8 python3 -B "$localdir/bench.py" "$d" 9 before bit shared >"$out/large.csv"
    taskset -c 8 python3 -B "$localdir/cli.py" "$d" full 3 before shared >"$out/full.csv"
    taskset -c 8 bash "$localdir/restart.sh" "$d" >"$out/restart.csv"
fi
python3 -B "$here/summary.py" "$out"/*.csv
if [[ ${PROFILE:-0} == 1 ]];then
    for v in "${versions[@]}";do
        bash "$here/profile.sh" "$d" "$v"
        cp "$d/$v."{1,2,3}.txt "$out/"
        timeout 115 taskset -c 4 bash "$here/ir.sh" "$d" "$v" | sed 's/[[:space:]]*$//' >>"$out/ir.txt"
    done
    bash "$here/samples.sh" "$d" "${versions[@]}" > "$out/profiles.tsv"
fi
if [[ ${COUNTS:-0} == 1 ]];then
    export CARGO_TARGET_DIR="$d/debug" CARGO_PROFILE_DEV_DEBUG=0 YUMARK_FONTS="$d/fonts"
    export YUAMI_CACHE=off YULANG_CACHE=off SOURCE_DATE_EPOCH=1800000000
    python3 -B "$here/probe.py" .
    cargo build --locked -j3 -p yu-core --features syntax,pdf --bin yuami
    for name in math paper;do
        (cd "$d/input/$name";timeout 100 taskset -c 2 "$d/debug/debug/yuami" article.yu -o "$d/$name-probe.pdf" 2>"$d/$name.trace")
    done
    for name in rows fit effects moments; do
        case $name in
           rows) file="$localdir/rows.yu";;
           fit) file=examples/22_variable_fit.yu;;
           effects) file=examples/10_effect_handler.yu;;
           moments) file=examples/15_grouped_moments.yu;;
        esac
        timeout 50 taskset -c 2 "$d/debug/debug/yuami" run --depth 65536 "$file" >"$d/$name.out" 2>"$d/$name.trace"||{ tail -c420 "$d/$name.trace";exit 1; }
        wc -l "$d/$name.trace"
    done
    python3 -B "$localdir/count.py" "$d"/{math,paper,rows,fit,effects,moments}.trace > "$out/counts.txt"
fi
ln -s before "$d/yuami-before"
ln -s bit "$d/yuami-after"
mkdir "$d/exact"
(
    cd "$d/exact"
    ln -s ../before base
    ln -s ../bit compact
    ln -s ../input input
    ln -s ../fonts fonts
)
bash notes/verification/2027-01-01-math-expansion/check.sh "$d/exact" >"$out/exact.tsv"
python3 -B notes/verification/2027-01-01-math-and-writers/check.py "$d" >"$out/extra.tsv"
