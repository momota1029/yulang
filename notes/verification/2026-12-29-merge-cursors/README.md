# 安定な並べ替えのマージ位置

[計画](plan.md)に沿い、左右の列から一つ選ぶたびに行っていた境界判定を減らした。
左の位置 `i`、右の位置 `j`、書き込み先 `k`、右の開始位置 `mid` は
`i + j = mid + k` を保つ。常に `mid ≤ j` なので `i ≤ k < n`。
左を使い切ると `j = k` になり、右から読める。
各対で一度だけ終端を `min(n, end)` に切り詰め、次の出力位置がそこに達したら
次の対に移る。末尾で左しかない対も処理できる。
同値なら左を優先する比較と[整列済みの先頭を飛ばす処理](../2026-12-29-sorted-prefix/README.md)は共通。
最悪時間 O(n log n)、補助領域 O(n) は同じ。

[Cursors.lean](Cursors.lean) の `MergeCursors` で自然数の位置関係を確認した。
`--trust=0` で `start`、`enough`、`takeLeft`、`takeRight` は `propext` と `Quot.sound`、
`rightAvailable`、`complete`、`stop` は加えて `Classical.choice` に依存する。
有限精度での算術、整列全体の安定性やコンパイラとの対応はこの補題の対象外。
別に[境界入力](../2026-12-29-sorted-prefix/edge.py)で公開関数 `order` と `rank` を
Python の結果と照合した。418 列、53,076 要素が一致した。

## 候補の選択

[試作](trials.py)は入力を作った後に同じソースから整列部分を抜き出した関数を呼ぶ。
関数冒頭の有限性検査は省いた。変更前の機械語実行系で同順位の多い 65,536 件を比べると、
[右の位置を保持](direct.txt)して対の終端で切り替えると −15.08%、
[毎回算出](derived.txt)すると −7.83%、[終端を対ごとに保持](limit.txt)すると −17.72%。
[範囲の読み込みを高速化](../2026-12-29-native-read-ranges/README.md)した後にも
[先頭と最後の案を直接比較](head.txt)した。後者は 1,024 件で −12.58%、
65,536 件で −5.14%。65,537 件では +4.10% で変化率の再抽出区間が 0 を含んだ。
後者を標準ライブラリに入れ、有限性検査も含む公開関数で測り直した。

## 公開関数の結果

WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`。
JIT 列は `jit` も有効。入力生成後の `say 0` から `say 1` の間に
出力の初期化や実行時の機械語生成を含む。表示、正解との全件照合はその外。
予熱 2 組、ABBA と BAAB を 8 組ずつ混ぜた 16 組。各版の組内 2 回の平均の中央値を ms で示す。
[通常版](plain.txt)・[JIT](public.txt)に範囲、短縮した組数と、連続 4 組を単位に
再抽出した変化率の中央 95% を記載。元データは同名の CSV。

| 処理 | 件数 | 通常版 | 変化 | JIT | 変化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 同順位の多い列の順序 | 1,024 | 0.477 → 0.390 | −18.31% | 0.427 → 0.374 | −12.40% |
| 同上 | 65,536 | 47.511 → 37.442 | −21.19% | 9.091 → 9.008 | −0.92% |
| 同上 | 65,537 | 56.926 → 42.831 | −24.76% | 11.545 → 10.204 | −11.61% |
| 値が散らばる列の順序 | 65,536 | 60.435 → 47.021 | −22.20% | 15.926 → 13.793 | −13.39% |
| 末尾で逆転する列の順序 | 65,536 | 5.781 → 4.225 | −26.92% | 3.754 → 2.939 | −21.71% |
| 同順位の多い列の平均順位 | 65,536 | 58.170 → 48.054 | −17.39% | 11.733 → 10.604 | −9.62% |

同順位の多い 65,536 件の JIT は短縮が 9/16 組、再抽出区間は −14.55% から +5.48% で判別できない。
整列済みならマージには入らないので、そこの変動は改善に数えない。
同順位の多い列では [JIT 前](dynamic-jit-counters.txt)と[後](limit-jit-counters.txt)で
機械語が処理した回数はともに 1,048,572。
[通常版の前](current-plain-counters.txt)と[後](limit-plain-counters.txt)でも
ローカルループはともに 1,048,574 回。1,024 件の[実行命令数](ir.tsv)は
6,415,870 → 5,283,625、末尾の逆転は 1,227,594 → 1,016,399。
反復内の仕事が減った。[計時](meter.tsv)は 110 起動、182.07 秒。

## 再現

[復元](versions.sh)する `current` と `dynamic` の差は JIT 用コードなので、
通常版の対照は `current` を使った。[比較器](../2026-12-29-ascending-order/measure.py)が
Python で独立に求めた順序、平均順位、中央値で結果を照合する。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-merge-cursors
m=$v/2026-12-29-ascending-order/measure.py
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" old dynamic limit
bash "$v/2026-12-29-column-scans/build.sh" "$w" current limit
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
trial_merge() {
    local file=$1 lib=$2 strategy=$3
    shift 3
    taskset -c 6-8 nice -n9 python3 -B "$d/trials.py" "$w/$lib-jit" lib/std/stats/order.yu "$strategy" "$@" > "$w/$file.csv"
    python3 -B "$d/trials.py" "$w/$file.csv"
}
for choice in direct derived limit; do
    trial_merge "$choice" old "$choice" order-{ties,scattered,late,down}-65536 order-ties-8192
done
trial_merge head dynamic direct:limit order-ties-{1024,8192,65535,65536,65537} order-{scattered,down,late,split32768}-65536
args=(order-ties-{1024,8192,65535,65536,65537} order-{scattered,down,late,split32768,sorted}-65536 rank-{ties,scattered}-65536 median-ties-65536)
mkdir "$w/inputs" "$w/public"
python3 -B "$m" --inputs "$w/inputs" "${args[@]}"
compare_merge() {
    local name=$1 before=$2 after=$3
    for lib in "$before" "$after"; do
        bash "$v/2026-12-29-stable-order/counters.sh" "$w/$lib-counter" "$w/$lib" "$w/inputs/"*.yu
    done
    taskset -c 6-8 nice -n10 python3 -B "$m" 16 "$w/$before" "$w/$after" "${args[@]}" > "$w/$name.csv"
    python3 -B "$m" 16 "$w/$name.csv"
}
compare_merge public dynamic-jit limit-jit
compare_merge plain current-rlib limit-rlib
for lib in current limit; do
    mkdir "$w/$lib-ir"
    python3 -B "$m" --inputs "$w/$lib-ir" order-{ties,late}-1024
    bash "$v/2026-12-29-column-scans/ir.sh" "$w/$lib-rlib" "$w/$lib-ir" order-{ties,late}-1024
    grep '^summary:' "$w/$lib-ir/"*.cg
done
python3 -B "$v/2026-12-29-sorted-prefix/edge.py" "$w/public"
for f in "$w/public/"*.yu; do
    "$w/limit-jit/yuami" run --depth 65536 "$f" > "$w/got"
    cmp "$w/got" "${f%.yu}.out"
done
```
