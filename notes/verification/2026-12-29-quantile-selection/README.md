# 分位点で読む順位に絞って安定に選ぶ

[計画](plan.md)。[分位点と中央値](../../../lib/std/stats/order.yu)のうち一つの確率を
与える呼び出しを扱う。入力が 2,048 件以上で 2⁵³ 件以下の場合、等間隔の 16 組を比べる。
上昇と下降が各 2 回以上ある場合だけ順位を選択する。これ以外の列、複数の確率を指定する
`quantiles` と、長さを整数として正確に扱う必要がある長い列では従来の安定整列を使う。
標本はどちらの経路を使うかだけを決める。有限性検査と確率の範囲検査は維持する。

第 1・第 2・第 3 四分点の**位置**にある値の中央を基準に、
小さい値と大きい値を入力順に取り出す。補間に必要な 1〜2 個の順位が片側にあれば
その側だけで続ける。等値の区間と重なれば、その区間の手前に必要なのは
左側の最後の最大値、直後に必要なのは右側の最初の最小値に限られる。
ゼロと等しい値は入力順に選び、符号を落とさない。補間は元の式を共有する。
長さ 128 未満になった場合と分割対象の合計が元の 8 倍を超える前に残りを整列する。
作業領域は O(n)。区間が幾何的に縮む場合は O(n)、最悪の場合も O(n log n)。

[Selection.lean](Selection.lean) は整列した左側、同値の区間、整列した右側を
連結したときの順位の変換、隣接と差し引いた件数の保存を扱う。`--trust=0` で
`lower`、`equal`、`upper` は `propext`、`adjacent` と `spent` は
`propext`、`Quot.sound` に依存。実際の分割と浮動小数点演算は検査の範囲外。

## 候補の選択

[試作](selection.py)では入力検査を省いて比較した。[隣接順位を一緒に探す案](pair.txt)は
65,536 件の散在入力の中央値で 10.590 → 1.311 ms に短縮したが、
同値だけの列で +197.55%、山型で +80.56%。[順位別の探索との比較](head.txt)では
散在入力で 1.588 → 1.014 ms。[経路を選ぶ案](adaptive.txt)は
山型が 2.636 → 0.497 ms、同値だけの列が 0.283 → 0.272 ms。
[標本の比較](sample.txt)では 8 組だけだと 32,768 件の散在入力を見落とした。
16 組では同じ入力が 6.070 → 0.939 ms となったのでこちらを採用した。
公開関数では端の順位も標本による判定後に扱い、符号付きゼロの抽出は共有する。

## 公開関数

WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf` に JIT 版だけ
`jit` を追加。入力作成後の `say 0` から `say 1` までに、入力検査と実行、必要な
機械語生成を含む。2 組予熱後、ABBA と BAAB 各 8 組を混ぜ、組内 2 回の平均の中央値を示す。
[通常版](plain.txt)と [JIT 版](jit.txt)に最小・最大と、連続 4 組ずつ再抽出した
変化率の中央 95% を併記した。元データは同名の CSV。

| 入力 | 通常版 (ms) | 変化 | 短縮 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `median-scattered-127` | 0.465 → 0.477 | +2.51% | 10/16 | 0.474 → 0.480 | +1.26% | 8/16 |
| `median-scattered-1024` | 0.344 → 0.349 | +1.40% | 5/16 | 0.427 → 0.425 | −0.52% | 4/16 |
| `median-scattered-2048` | 0.718 → 0.262 | −63.42% | 16/16 | 0.764 → 0.278 | −63.58% | 16/16 |
| `median-scattered-4096` | 1.591 → 0.549 | −65.48% | 16/16 | 2.638 → 0.590 | −77.62% | 16/16 |
| `median-scattered-8192` | 3.316 → 0.764 | −76.96% | 16/16 | 3.314 → 0.836 | −74.78% | 16/16 |
| `median-scattered-32768` | 15.684 → 0.603 | −96.15% | 16/16 | 7.214 → 1.125 | −84.41% | 16/16 |
| `median-scattered-65535` | 33.807 → 0.598 | −98.23% | 16/16 | 10.334 → 1.250 | −87.91% | 16/16 |
| `median-scattered-65536` | 34.634 → 0.837 | −97.58% | 16/16 | 11.086 → 1.562 | −85.91% | 16/16 |
| `median-scattered-65537` | 38.056 → 0.646 | −98.30% | 16/16 | 10.489 → 1.269 | −87.90% | 16/16 |
| `median-scattered-131072` | 90.271 → 1.539 | −98.30% | 16/16 | 21.427 → 1.946 | −90.92% | 15/16 |
| `median-ties-65536` | 33.956 → 0.321 | −99.06% | 16/16 | 7.982 → 0.977 | −87.76% | 16/16 |
| `median-same-65536` | 0.144 → 0.148 | +2.82% | 5/16 | 0.400 → 0.434 | +8.52% | 6/16 |
| `median-down-65536` | 0.297 → 0.317 | +6.71% | 8/16 | 1.013 → 1.015 | +0.22% | 5/16 |
| `median-sorted-65536` | 0.194 → 0.212 | +8.92% | 2/16 | 0.375 → 0.384 | +2.34% | 6/16 |
| `median-late-65536` | 1.395 → 1.443 | +3.43% | 6/16 | 1.176 → 1.370 | +16.54% | 3/16 |
| `median-peak-65536` | 16.302 → 0.224 | −98.63% | 16/16 | 4.125 → 0.821 | −80.11% | 16/16 |
| `low-scattered-65536` | 39.190 → 0.049 | −99.87% | 16/16 | 11.098 → 0.061 | −99.45% | 16/16 |
| `quarter-scattered-65536` | 41.155 → 0.361 | −99.12% | 16/16 | 10.346 → 0.900 | −91.30% | 16/16 |
| `high-scattered-65536` | 44.458 → 0.149 | −99.67% | 16/16 | 9.485 → 0.393 | −95.86% | 16/16 |

[通常版の 4,096 件の動的命令数](ir.tsv)は散在入力の中央値が
23,199,311 → 6,281,540、山型が 11,597,269 → 256,129。
整列済みでは 257,684 → 278,634 と増えた。
[通常版の前](plain-before-counters.txt)と[後](plain-after-counters.txt)、
[JIT 版の前](jit-before-counters.txt)と[後](jit-after-counters.txt)に経路別の件数を残した。

整列済みと最後だけ小さい列で JIT 版に遅れが見えたため、各 48 組を追加した。
[通常版](plain-repeat.txt)で散在と同値多数が −97.59%、−99.13%、
[JIT 版](jit-repeat.txt)では −84.64%、−88.75%。いずれも全組で短縮した。
追加分のうち整列済み、同値だけ、降順、最後の逆転は両版とも再抽出区間に 0 を含む。
最後の逆転の JIT 版は +11.94%（−0.35 から +15.32%）で、遅れを否定するには至らない。

[独立の参照値](edges.py)は長さ 127〜65,537、2 種の分布、山型、同値、
符号の異なるゼロと、分割が偏り続ける 4,096 件の入力を含む。
71 プログラム、両版で 11 確率の個別呼び出しと一括呼び出し、中央値、入力列の全件を照合した。
[計時](meter.tsv)は候補と追加の計測を含め 232 起動、243.95 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-quantile-selection
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" tworuns turned quantile
bash "$v/2026-12-29-column-scans/build.sh" "$w" turned quantile
source "$v/2026-12-29-descending-order/runs.sh"
compiler=tworuns
driver=$d/selection.py
trial_order pair turned before pair median-scattered-{127,1024,8192,32768,65535,65536,65537,131072} median-{ties,same,down,sorted,late,peak}-65536 {low,quarter,high}-scattered-65536
trial_order head turned single pair median-scattered-65536 median-{ties,same,down,sorted,late,peak}-65536 {low,quarter,high}-scattered-65536
trial_order adaptive turned before adaptive median-scattered-{127,1024,2048,4096,8192,32768,65535,65536,65537,131072} median-{ties,same,down,sorted,late,peak}-65536 {low,quarter,high}-scattered-65536
trial_order sample turned adaptive balanced median-scattered-{2048,32768,65536} median-{ties,same,sorted,down,late,peak}-65536
args=(median-scattered-{127,1024,2048,4096,8192,32768,65535,65536,65537,131072} median-{ties,same,down,sorted,late,peak}-65536 {low,quarter,high}-scattered-65536)
mkdir "$w/inputs"
python3 -B "$driver" --inputs "$w/inputs" "${args[@]}"
python3 -B "$d/edges.py" "$w/edges"
for mode in jit rlib; do
    for t in turned quantile; do
        bash "$v/2026-12-29-stable-order/counters.sh" "$w/$t-count" "$w/$t-$mode" "$w/inputs/"*.yu
    done
    taskset -c 6-8 python3 -B "$driver" --measure "$w/turned-$mode" "$w/quantile-$mode" "${args[@]}" > "$w/$mode.csv"
    python3 -B "$driver" "$w/$mode.csv"
    taskset -c 6-8 python3 -B "$driver" --repeat "$w/turned-$mode" "$w/quantile-$mode" median-{sorted,same,down,late,scattered,ties}-65536 > "$w/$mode-repeat.csv"
    python3 -B "$driver" --repeat "$w/$mode-repeat.csv"
    for f in "$w/edges/"*.yu; do
        "$w/quantile-$mode/yuami" run --depth 65536 "$f" > "$w/got"
        cmp "$w/got" "${f%.yu}.out"
    done
done
ir=({median-scattered,median-ties,median-sorted,median-peak,low-scattered,quarter-scattered,high-scattered}-4096)
for t in turned quantile; do
    mkdir "$w/ir-$t"
    python3 -B "$driver" --inputs "$w/ir-$t" "${ir[@]}"
    bash "$v/2026-12-29-column-scans/ir.sh" "$w/$t-rlib" "$w/ir-$t" "${ir[@]}"
done
```
