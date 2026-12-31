#!/usr/bin/env bash
# Use a new directory. One invocation reproduces one variant.
set -euo pipefail
ulimit -c 0
ulimit -s 65536
export LC_ALL=C YUAMI_CACHE=off YULANG_CACHE=off
mkdir "$1"
out=$(realpath "$1")
cpu=$2
other=$3
here=$(realpath "$(dirname "$0")")
notes=$here/..
orig=$notes/2026-12-31-first-vm
dispatch=$notes/2026-12-31-portable-dispatch
ordered=$notes/2026-12-31-ordered-stores
hand=$notes/2026-12-31-loop-handoff
first=$notes/2026-12-31-first-traversal
link=$notes/2026-12-29-word-counts/link.sh
d=$(mktemp -d "$out/work.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
trap 'exit 1' HUP INT TERM

mkdir "$d/control" "$d/plain"
cp "$notes/2026-12-31-call-windows"/daily/*.yu "$notes/2026-12-30-ssa-callbacks"/daily/{bank,log,wordcount}.yu "$d/control/"
python3 -B "$notes/2026-12-31-loop-memory/cases.py" prepare "$d"
python3 -B "$ordered/cases_multi.py" prepare "$d"
python3 -B "$notes/2026-12-31-short-entry/reentry.py" prepare "$d/reentry"
python3 -B "$dispatch/paths.py" prepare "$d/paths"
bash "$dispatch/layout.sh" "$d"
python3 -B "$orig/ranges.py" prepare "$d"
ln -s "$d/ranges" "$d/plain/ranges"
python3 -B "$here/streams.py" prepare "$d"
ln -s "$d/streams" "$d/plain/streams"
base=6d8a6e73cdf665de0209387b2b860414a661f322
initial=4751038494fb25e9a590ec806f757f476ec3e060
case ${4:-final} in
    initial) candidate=$initial ;;
    isolated) candidate=2c9aea0c71f0271bed9ce335dd4c7465c90dca2d ;;
    direct) candidate=29b23790e95ae65147e93c0667c158499f672b37 ;;
    final) candidate=25e43697cfc185d6c6f0bc463900c1c78d103bbb ;;
    inputs)
        cp -R "$d"/{cases,control,ranges,streams} "$out"
        cp -R "$d/paths/cases" "$out/paths"
        exit 0 ;;
    *) exit 2 ;;
esac
mkdir "$d/src" "$out"/{plain,jit,controls,layout,second}
git archive "$base" | tar xf - -C "$d/src"
bash "$here/past.sh" "$d" >"$out/past.log" 2>&1
bash "$here/count.sh" "$d" "$d/plain/run-past" "$cpu" >"$out/count-past.tsv"
for v in base jit; do
    if [[ $v == jit ]]; then
        git diff --binary "$initial^" "$candidate" -- crates | git -C "$d/src" apply
    fi
    for mode in plain jit; do
        root=$d
        features=syntax,pdf,jit
        if [[ $mode == plain ]]; then root=$d/plain; features=syntax,pdf; fi
        export CARGO_TARGET_DIR=$root/target
        bin=$CARGO_TARGET_DIR/release
        (
            cd "$d/src"
            if [[ $v == jit ]]; then cargo clean --release --locked -p yu-core; fi
            cargo build --release --locked -p yu-core -j5 --features "$features" --lib
        ) >"$out/$mode-$v.log" 2>&1
        bash "$first/cold-link.sh" "$bin" "$root/run-cold-$v"
        bash "$notes/2026-12-30-map-and-text/link.sh" "$bin" "$root/run-$v"
        bash "$link" "$notes/2026-12-30-indexed-sums/check.rs" "$bin" "$root/check-$v"
        "$root/check-$v" "$d/streams/"*.yu >"$out/$mode/streams-$v.tsv"
        bash "$link" "$hand/steps.rs" "$bin" "$root/steps-$v"
        "$root/steps-$v" "$d/streams/"*.yu >"$out/$mode/steps-$v.tsv"
        if [[ $mode == plain && $v == jit ]]; then
            sed -e '/for _ in 0\.\.16 {/,/^                }$/d' \
                -e 's/let expected = p.observe(DEPTH).unwrap().0;/let expected = fs::read(path.with_extension("out")).unwrap();/' \
                "$notes/2026-12-31-node-storage/alloc.rs" >"$d/requests.rs"
            bash "$link" "$d/requests.rs" "$bin" "$d/alloc"
            bash "$link" "$here/registers.rs" "$bin" "$d/registers"
            bash "$here/reserve.sh" "$d" "$out/reserve" "$d/alloc" "$d/registers"
        fi
    done
    bash "$here/layout.sh" "$d" "$v" "$out"
    bash "$here/count.sh" "$d" "$d/plain/run-$v" "$cpu" >"$out/count-$v.tsv"
    bash "$orig/trace.sh" "$d/plain" "$cpu" "$v" >"$out/trace-$v.tsv"
done
python3 -B "$here/frames.py" "$d/plain" >"$out/frames.tsv"
for mode in plain jit; do
    for x in steps streams; do cmp "$out/$mode/$x-base.tsv" "$out/$mode/$x-jit.tsv"; done
done
bash "$here/pairs.sh" "$d" "$out/controls" "$cpu" controls
bash "$here/pairs.sh" "$d" "$out/layout" "$cpu" layout
bash "$here/pairs.sh" "$d" "$out/second" "$other" second
bash "$orig/compare.sh" "$d" "$out" "$cpu"
bash "$here/confirm.sh" "$d" "$out" "$other"
python3 -B "$orig/summary.py" "$out" >"$out/summary.tsv"
python3 -B "$here/results.py" "$out" >"$out/results.tsv"
