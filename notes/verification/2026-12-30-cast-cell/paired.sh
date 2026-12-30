set -euo pipefail
ulimit -c 0;ulimit -s 65536
out=$(realpath -m "$1")
mkdir "$out"
cp "$V2/st/d2000.csv" "$out"
cp "$V2/sc/"{w3_float_calc,fx_orig}.yu "$out"
cd "$out"
export YUAMI_CACHE=off YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
for ((i=0;i<$4;i++));do
    order="after before"
    if ((i%2));then order="before after";fi
    for tag in $order;do
        cli=$3/yuami
        if [[ $tag == before ]];then cli=$2/yuami;fi
        for k in w3_float_calc fx_orig;do
            /usr/bin/time -a -o "$out/../meter.tsv" -f "$tag-$k\t1\t%e\t%x" timeout 144 taskset -c "$5" "$cli" "$k.yu" >"$tag-$i-$k.out" 2>"$tag-$i-$k.err" || { head -3 "$tag-$i-$k.err"|cut -c1-117;exit 1; }
            echo "$tag $k $i $(tail -2 "$tag-$i-$k.out"|paste -sd" ")"
        done
    done
done
for tag in *.out;do cmp <(sed -n '1~2p' "$tag") <(sed -n '1~2p' "before-0-${tag##*-}");done
# An optional release with jit. Keep its trials separate from the interleaved pair.
if (( $# > 5 )); then
    mkdir jit
    for ((i=0; i<$4; i++)); do
        for k in w3_float_calc fx_orig; do
            timeout 144 taskset -c "$5" "$6/yuami" "$k.yu" >"jit/$i-$k.out"
            cmp <(sed -n '1~2p' "jit/$i-$k.out") <(sed -n '1~2p' "before-0-$k.out")
        done
    done
fi
