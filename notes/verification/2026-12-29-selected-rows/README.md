# 数値で行を選択する折り畳み

[計画](plan.md)の結果、整数または浮動小数点の列と定数や捕捉値の比較を、
既存の真理値表の 1 変数として使うようにした。対象は既に読み出しの範囲を検査した列。
元の行番号か元の列の値を追加する場合に適用する。比較の結果を `not` や真偽の分岐で
加工しても適用できる。それまでの走査では 128 要素単位で比較結果と条件の中間値を作っていた。
今回の処理も O(n)。行の順序、蓄積済みの接頭辞、元の値のビット列を保つ。

- `a < x` は `x > a` として読む。NaN のときの真偽を変えず、正負のゼロは等しい。
  真理値表は比較の後で適用する。複数の数値比較や真偽列との混在、検査命令、除算や
  オーバーフローし得る演算があれば、書き込み前に従来の経路に戻る。
- [Threshold.lean](Threshold.lean) は比較で得た真偽の値を 2 通りの表に通す操作と、
  その後の [選択と追加](../../../lean/Yulang/RegisterCalls.lean)を扱う。
  `lean/` で `lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-selected-rows/Threshold.lean`
  を実行。`Threshold.bit` は公理を使わず、`Threshold.select` は `propext`、`Quot.sound` を使う。
  各比較の Rust 実装、行番号の表現やバッファとの対応はこの証明の外にある。
- `syntax,pdf` の `machine::lanes::` 34 件が両試作で通過。新規テストで整数の上下限、
  ±0、非正規化数、無限大と NaN を含む列としきい値、左右両順、比較後の反転、
  負の位置からの行番号、列の値、接頭辞、検査命令のある場合を逐次処理と比較した。

## 観測

[開発ビルドで得た計算の一覧](wvar.txt)で、重みの最初の 0 を見つけた後、残り
199,999 行で比較、反転、選択を行うことを確認した。[通常の母分散](variance.txt)には
この処理がない。比較の各版は [列の走査](../2026-12-29-column-scans/README.md)で
使った標準ライブラリ変更後を基準とする。同じ機器、ビルド条件、集計方法を使用した。
Callgrind による用意済み 20 万行の [重み付き母分散の命令数](ir.tsv)は
14,971,507 → [第一案](threshold.patch) 13,112,949 → 採用した `e9158dbc90` 11,350,835。
第一案では関数ポインタの呼び出しが行ごとに残った。採用版は型と比較の選択を列ごとに行う。

[重み付き母分散](typed.csv) と [行の追加](typed-filters.csv) を基準と 128 組ずつ比較。
中央値は 1 組内の各版 2 回の平均から求めた（ms）。ABBA と BAAB を 64 組ずつ、
予熱は両順 1 組ずつ。変化率の 95% 区間は連続 4 組を単位に 5,000 回復元抽出した目安。
第一案の [重み付き母分散](threshold.csv)と [行の追加](threshold-filters.csv)は別の回であり、
各回の基準に対する差を比較する。

| 計算 | 基準 → 採用版 (ms) | 変化率 | 95% 区間 (%) | 短縮した組 / 128 |
| --- | ---: | ---: | ---: | ---: |
| 重み付き母分散（用意済み） | 1.924 → 1.688 | −12.27% | −14.06〜−9.62 | 110 |
| 同（列生成込み） | 2.233 → 2.056 | −7.94% | −10.90〜−5.06 | 95 |
| 同（並べ替え済み） | 4.551 → 4.366 | −4.07% | −7.41〜−1.75 | 91 |
| 昇順の実数としきい値 | 0.386 → 0.268 | −30.47% | −31.89〜−28.46 | 125 |
| 飛び飛びの位置 | 0.416 → 0.320 | −23.19% | −27.53〜−20.96 | 125 |
| 接頭辞あり | 0.370 → 0.291 | −21.30% | −25.26〜−16.64 | 122 |
| 逆順の整数比較 | 0.474 → 0.295 | −37.68% | −44.48〜−36.52 | 127 |
| 真偽列（対照） | 0.214 → 0.206 | −3.81% | −9.20〜+1.15 | 69 |

[しきい値の試験](filters.py)は 20 万行から行番号を集める演算。各回で長さと選ばれた
5 か所の値を照合。第一案の `payload` だけは数値そのものを追加した。
[行番号](scattered.txt)と違い [値を返す呼び出し](payload.txt)では条件付き追加が
一括実行の段階に届かず、39.373 → 39.500 ms で差が見られなかった。
この例の式と追加内容の違いは別途調べることにした。

## 再現

[バージョンの復元](versions.sh)で実験に使った yu-core のソースを照合した。
保存した 4 種の記録を [集計器](../2026-12-29-column-scans/balance.py)で再計算して一致した。
各コマンドはリポジトリのルートから実行する。開発ビルドで中間段階を表示する場合は
`stream` の複製で [観測用の変更](trace.py)を適用し、`syntax,pdf` の
`yuami` に [入力生成](../2026-12-29-column-scans/ir.sh)の `wvar.yu` と
`variance.yu`、`filters.py` の `prepare` で作る `payload.yu` と `scattered.yu` を渡す。
標準エラーの `LANES` で始まる行を保存した。性能比較では観測用の変更を使わない。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
c=$v/2026-12-29-column-scans
d=$v/2026-12-29-selected-rows
for k in threshold typed; do
    python3 -B "$c/balance.py" "$d/$k.csv"
    python3 -B "$d/filters.py" "$d/$k-filters.csv"
done
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" stream threshold typed
cd "$w/stream"
export YUAMI_CACHE=off YULANG_CACHE=off
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
for k in stream threshold typed; do
    b=$w/$k-rlib
    mkdir "$b-ir"
    nice -n 13 taskset -c 6,7 bash "$c/ir.sh" "$b" "$b-ir" wvar
    if [[ $k == stream ]]; then continue; fi
    nice -n 9 taskset -c 6-8 python3 -B "$c/balance.py" "$w/stream-rlib" "$b" wvar >"$w/$k.csv"
    cases=()
    if [[ $k == typed ]]; then cases=(increasing scattered prefix integer bools); fi
    nice -n 9 taskset -c 6-8 python3 -B "$d/filters.py" "$w/stream-rlib" "$b" "${cases[@]}" >"$w/$k-filters.csv"
done
```

[計時](meter.tsv)は 4 回の中間段階の観測、2 回の命令数、重み付き母分散 2 回各 7 起動、
行選択 13 起動と 11 起動で 44 起動、118.96 秒。前回の基準の命令数を含めても
45 起動、123.09 秒（許可枠 120 起動、40 分）。
