# 欠損と数値のゼロを区別する

`std::bioc::missing` の `masked_matrix` は、欠損の位置を値から独立に持つ。
測定できなかった位置には、欠損の印として使うための特殊な数値を用意する必要がない。
疎行列で省略された数値の 0 は、欠損位置に指定しない限り観測値に含める。

## 表から数値列を指定する

地点 A の `x` は観測された 0 で、地点 B の `x` は空欄である。
`x` の平均は (0 + 6 + 3) / 3 = 3 になる。
最後の行は、各列の観測値の平均でその列の欠損だけを埋める例。

```yulang
use std::stats::table::*
use std::bioc::missing::*
use std::bioc::delayed::*

my table = delimited "," "site,x,y\nA,0,1\nB,,2\nC,6,NA\nD,3,9\n"
my v = table.masked_table_at [1,2]
say: v.row_any_missing
say: v.complete_row_indices
say: v.col_missing_counts
say: v.col_observed_means
say: (v.fill_masked_cols v.col_observed_means).realize
```

```text
[false, true, true, false]
[0, 3]
[1, 1]
[3.0, 4.0]
[[0.0, 1.0], [3.0, 2.0], [6.0, 4.0], [3.0, 9.0]]
```

`masked_table_at ids table` は [統計表](../stats/README.md)の `numeric_columns_at` と同じく、
見出しのある表から 0 始まりの列番号を重複なく 1 個以上指定する。
空欄と `NA` を欠損とし、数値を解釈できない欄では停止する。
見出しを除いた行番号も 0 から数える。

- `masked_columns block` は `std::stats::missing` の数値ブロックを受け取る。
  `block.columns` と `block.masks` の外側は列、内側は行である。
- `as_numeric_columns m` で同じ形式に戻せる。欠損位置には仮の 0 と `false` を置く。
  全列を実体化するため、大きな行列では先に `masked_subset` で範囲を選ぶ。
  [列の組ごとの相関](../stats/preparation.md#列の組ごとに欠測を除く)にも使える。

## 行列に欠損位置を付ける

`MissingPositions` のメソッドは関数としても呼べる。
`a.with_missing rows cols` と `with_missing rows cols a` は同じ結果になる。
二重リスト、配列、[遅延行列](sources.md)、[圧縮列](sparse.md)に対応する。

| 呼出し | 指定するもの |
| --- | --- |
| `a.with_presence flags` | 行列と同じ形の真偽値。`true` が観測済み、`false` が欠損 |
| `a.with_missing rows cols` | 長さの等しい行番号と列番号の列。対応する位置を欠損とする。同じ座標の重複は 1 件 |
| `a.with_missing_pattern pattern` | 同じ形の圧縮列。非ゼロ位置を欠損とする。値の符号や大きさは問わない |

```yulang
use std::bioc::missing::*
use std::bioc::sparse::*
use std::bioc::delayed::*

my a = [[0.0,1.0,8.0],[4.0,0.0,2.0]]
my m = (sparsify a).with_missing [0,0,1] [0,2,2]
say: m.row_missing_counts
say: m.col_any_missing
say: m.row_observed_means
say: m.complete_col_indices
say: (m.fill_masked (-1.0)).realize
```

```text
[2, 1]
[true, false, true]
[1.0, 2.0]
[1]
[[-1.0, 1.0, -1.0], [4.0, 0.0, -1.0]]
```

`missing_at i j` は 1 か所を調べる。`row_any_missing` と `col_any_missing` は欠損を含むか、
`row_missing_counts` と `col_missing_counts` は欠損の個数を返す。
`complete_row_indices` と `complete_col_indices` は欠損のない行・列の位置を元の順に返す。
いずれも測定値を読まない。
[R の rowAnyNAs と colAnyNAs](https://www.bioconductor.org/packages/release/bioc/manuals/MatrixGenerics/man/MatrixGenerics.pdf#page=5)
との照合では、R で `NA` を置いた位置に対応するビットを `false` にした。
マスクにない非有限値は、集計時に読み出すとエラーになる。

## 観測値を集計する

`masked_subset rows cols` は指定順に両軸を選ぶ。同じ位置を何度でも選べる。
`masked_transpose` は値と欠損位置を一緒に転置する。
次の例の読み手は対角位置で停止するが、欠損位置を除く集計と変換は最後まで進む。

```yulang
use std::stats::*
use std::stats::missing::*
use std::bioc::delayed::*
use std::bioc::missing::*

my a = delayed 3 3: \i j ->
    if i == j: builtin::abort "unavailable" else: 10.0*i+j
my flags = [[false,true,true],[true,false,true],[true,true,false]]
my m = a.with_presence flags
say: m.summarize_observed_rows sum
say: (m.masked_subset [1,0,1] [0,1]).col_missing_counts
my block = m.as_numeric_columns
say: block.masks
say: block.masked_columns.col_observed_means
```

```text
[3.0, 22.0, 41.0]
[1, 2]
[[false, true, true], [true, false, true], [true, true, false]]
[15.0, 11.0, 7.0]
```

各行・列の中で観測された測定値だけを使う。分散と標準偏差の分母は観測数 − 1。
観測数が 0 の合計は 0。ほかの計算で必要な最小観測数を満たさない場合は停止する。

| 行 | 列 | 結果 |
| --- | --- | --- |
| `row_observed_sums` | `col_observed_sums` | 合計 |
| `row_observed_means` | `col_observed_means` | 平均 |
| `row_observed_vars` | `col_observed_vars` | 標本分散 |
| `row_observed_sds` | `col_observed_sds` | 標本標準偏差 |
| `row_observed_mins` | `col_observed_mins` | 最小値 |
| `row_observed_maxs` | `col_observed_maxs` | 最大値 |
| `row_observed_medians` | `col_observed_medians` | 中央値 |
| `row_observed_quantiles ps` | `col_observed_quantiles ps` | type 7 の分位点 |
| `row_observed_iqrs` | `col_observed_iqrs` | 四分位範囲 |
| `row_observed_mads` | `col_observed_mads` | 絶対偏差の中央値の 1.4826 倍 |

この表の関数は疎行列の値と欠損位置を列ごとに照合し、観測数と残った非ゼロ値から計算する。
行ごとに計算するときは圧縮列を一度転置する。
`summarize_observed_rows f` と `summarize_observed_cols f` は任意の集計関数を使うために、
各行または各列の観測値を 0 も含めて元の順に展開し、`f` に渡す。
全位置が欠損なら空のリストを渡す。

## 重みを付けて観測値を集計する

重みは欠損を取り除く前の軸に合わせる。行ごとの集計には列数分、列ごとの集計には行数分を渡す。
各位置の値が欠損ならその位置の重みも飛ばす。次の例では 2 列目の 100 は欠損で、
最初と 3 列目の 0 はどちらも観測値。平均は (1×0 + 2×0 + 5×10) / (1+2+5) になる。

```yulang
use std::bioc::sparse::*
use std::bioc::missing::*

my a = sparsify [[0.0,100.0,0.0,10.0]]
my x = a.with_missing [0] [1]
say: x.row_observed_weighted_means [1.0,99.0,2.0,5.0]
say: x.row_observed_frequency_medians [1,99,3,4]
```

```text
[6.25]
[5.0]
```

| 行 | 列 | 結果 |
| --- | --- | --- |
| `row_observed_weighted_means w` | `col_observed_weighted_means w` | 重み付き平均 |
| `row_observed_weighted_vars w` | `col_observed_weighted_vars w` | 相対重みの補正分散 |
| `row_observed_weighted_sds w` | `col_observed_weighted_sds w` | 補正分散の平方根 |
| `row_observed_weighted_pvars w` | `col_observed_weighted_pvars w` | 重み付き母分散 |
| `row_observed_weighted_psds w` | `col_observed_weighted_psds w` | 重み付き母標準偏差 |
| `row_observed_frequency_vars counts` | `col_observed_frequency_vars counts` | 整数回繰り返した標本の分散 |
| `row_observed_frequency_sds counts` | `col_observed_frequency_sds counts` | 同じ標本の標準偏差 |
| `row_observed_weighted_medians w` | `col_observed_weighted_medians w` | 重みの中心間で補間した中央値 |
| `row_observed_weighted_mads w` | `col_observed_weighted_mads w` | 同じ補間で求めた MAD の 1.4826 倍 |
| `row_observed_weighted_medians_r w` | `col_observed_weighted_medians_r w` | 観測値を R と同じ順で補間した中央値 |
| `row_observed_weighted_medians_with rule w` | `col_observed_weighted_medians_with rule w` | 観測値の重みが半分で分かれるときに `rule` で選ぶ中央値 |
| `row_observed_weighted_mads_r w` | `col_observed_weighted_mads_r w` | 同じ順序規則で求めた MAD の 1.4826 倍 |
| `row_observed_frequency_medians counts` | `col_observed_frequency_medians counts` | 整数回繰り返した標本の中央値 |
| `row_observed_frequency_mads counts` | `col_observed_frequency_mads counts` | 同じ標本の MAD の 1.4826 倍 |

分母と補間規則は[欠損のない行列](summaries.md)と同じ。重みはすべて非負で有限、
反復回数は非負の整数を使う。欠損位置に付けた重みもこの条件を満たす必要がある。
観測分の重みの合計は正、補正分散とその平方根では正の重みが 2 個以上必要。
反復回数の分散と標準偏差は、観測分の回数の合計が 2 以上必要である。
条件を満たさない行や列が一つでもあれば停止する。

通常の圧縮列の集計では重みを一度準備し、列ごとに欠損位置の寄与を差し引く。
中央値の補間では同値を元の順に扱い、観測された 0 の個数に比例する中間列を作らない。

`_r` を付けると、欠損位置と重み 0 の位置を除いてから、暗黙の 0 も含めた
観測値を一行または一列ずつ並べ替える。欠損位置の値は読み出さない。
次の例では 9 を除外し、残る二つの 0 に重み 1 と 3 を対応させる。

```yulang
use std::bioc::sparse::*
use std::bioc::missing::*
use std::stats::weights::*

my m = sparsify [[0.0,9.0,0.0,-35.0]]
my observed = m.with_missing [0] [1]
my w = [1.0,6.0,3.0,4.0]
say: observed.row_observed_weighted_medians w
say: observed.row_observed_weighted_medians_r w
say: observed.row_observed_weighted_medians_with tie_min w
say: observed.row_observed_weighted_medians_with tie_max w
```

```text
[-7.0]
[-15.0]
[-35.0]
[0.0]
```

[R で使う関数の選び方](matrix-generics.md#重みの解釈)と
[同値の順序による差](../stats/covariance.md#同値の順序を-r-の-matrixstats-に合わせる)も参照。

## 欠損位置を補って数値行列に戻す

`fill_masked value` は一定値、`fill_masked_rows xs` は行ごと、`fill_masked_cols xs` は
列ごとの有限値で補う。返り値は `delayed_matrix` である。
読み出しが必要になったときに、その位置に応じて観測値または補う値を返す。
訓練用と評価用の表がある場合、訓練用の表で求めた補完値を保存して両方に適用できる。

## 訓練時の補完値で別の地点を射影する

[Playground](../../web/playground/README.md) の「データ」から「欠損補完と主成分分析」を選ぶ。
例の検索欄に `PCAtools` と入力しても見つかる。

[実行例](observed_pca.yu)は地点 A〜D の 2 項目 `level` と `drift` を集計し、
それぞれの観測値の平均 1 と 4 で欠損を補う。`annotated_pca` に渡すときに転置し、
測定項目を行、地点を列にする。中心化後の各項目の二乗和は 2 と 8、内積は 0 なので、
第 1 主成分は `drift`、第 2 主成分は `level` の向きになる。

地点 E〜G の表では 2 項目の列順が逆になっている。
補完値を `match_keys` と `gather` でこの表の順に並べ、欠損だけを補う。
`project_source` には読み込んだ順の項目名を渡す。項目を対応させてから、
A〜D で決めた中心と負荷量で得点を求める。E〜G から平均や主成分を求め直す必要はない。

[実行結果](observed_pca.yu)

```text
[1.0, 4.0]
[80.0, 20.0]
[E, F, G]
[[5.0, 3.0], [0.0, 1.0], [-1.0, 0.0]]
```

`match_keys ids incoming` は、新しい表の各項目が訓練表の何番目にあるかを返す。
例えば訓練時の順が `level,drift,noise`、新しい順が `drift,noise,level` なら
`[1,2,0]` になる。表に別の項目もあるときは、使う項目だけを列番号で選んでおく。
訓練表にない項目は `-1` になり、`gather` が範囲外として扱う。
[3 列の順をすべて試す例](../../notes/verification/2026-12-23-bioc-library.md#3-列の並べ替えと全項目が欠けた地点)では、
新しい地点の全項目が空欄の場合も R の予測と照合した。

[検査記録](../../notes/verification/2026-12-23-bioc-missing.md)に、
圧縮した欠損位置と観測列の関係、検査範囲をまとめた。
