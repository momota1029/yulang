# Run from the checkout root with the name of one comparison directory.
set -euo pipefail
v=$PWD/notes/verification
d=$v/2026-12-29-partition-readers
folder=$v/${1:?comparison directory name}
modes=(jit)
keys=({iqr,q3,q4,q6,q8,q9,q10,q12,q13,q16}-{scattered,ties}-65536
      {q4,q8,q12}-scattered-{8192,16384,32768} {q12,q16,q17}-{scattered,ties}-131072
      {median,q4,q12}-sorted-65536 repeat{4,12}-scattered-65536 repeat16-scattered-131072)
case $1 in
    2026-12-29-partition-readers) a=picks; b=common; modes+=(plain) ;;
    2026-12-30-selection-steps) a=common; b=step ;;
    2026-12-30-quantile-leaves) a=common; b=small; modes+=(plain) ;;
    2026-12-30-packed-thresholds) a=joint; b=cut ;;
    2026-12-30-selected-levels) a=cut; b=groups ;;
    2026-12-30-last-partition) a=groups; b=last ;;
    *) exit 2 ;;
esac
if [[ $b == groups || $b == last ]]; then
    keys=({iqr,q4,q8,q12,q13,q16,q19,q20,q24,q25,q32,q33,q48,q49,q64}-{scattered,ties}-65536
          {q4,q12,q16,q24,q25}-scattered-{4096,8192,32768}
          {q16,q32,q48,q64,q65}-scattered-131072 {q4,q16,q48}-sorted-65536
          repeat{16,24,32,48}-scattered-65536)
fi
w=$(bash "$folder/versions.sh" "$(mktemp -d)/work")
printf '%s\n' "$w"
ln -s "$w/old" "$w/control"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
mkdir "$w/inputs"
python3 -B "$d/levels.py" --inputs "$w/inputs" "${keys[@]}"
python3 -B "$d/edges.py" "$w/edges"
if [[ $b == groups ]]; then
    python3 -B "$d/edges.py" "$w/expanded" --expanded
fi
for mode in "${modes[@]}"; do
    if [[ $mode == jit ]]; then
        bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" "$a" "$b"
        suffix=jit
    else
        bash "$v/2026-12-29-column-scans/build.sh" "$w" "$a" "$b"
        suffix=rlib
    fi
    (
        cd "$w/current"
        x=$w/$a-$suffix
        y=$w/$b-$suffix
        for bin in "$x" "$y"; do
            bash "$v/2026-12-29-stable-order/counters.sh" "$bin-counter" "$bin" "$w/inputs/"*.yu >"$bin-counters.txt"
        done
        taskset -c 6-8 python3 -B "$d/levels.py" --measure "$x" "$y" "${keys[@]}" > "$w/$mode.csv"
        python3 -B "$d/levels.py" "$w/$mode.csv"
        for src in "$w/edges/"*.yu "$w/expanded/"*.yu; do
            if [[ -f $src ]]; then
                "$y/yuami" run --depth 65536 "$src" >"$src.got"
                cmp "${src%.yu}.out" "$src.got"
            fi
        done
        for src in "$d/failures/"*.yu; do
            for bin in "$x" "$y"; do
                if "$bin/yuami" run --depth 65536 "$src" >"$bin.err" 2>&1; then exit 1; fi
            done
            cmp "$x.err" "$y.err"
        done
    )
done
