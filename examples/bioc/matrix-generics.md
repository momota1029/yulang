# MatrixGenerics の関数から探す

R の [MatrixGenerics 1.22.0](https://www.bioconductor.org/packages/release/bioc/manuals/MatrixGenerics/man/MatrixGenerics.pdf)
で公開された `row`・`col` で始まる各 38 名から、Yulang で対応する計算を探す表。
R の名前を行と列で 1 組にまとめた。`rowSums` と `rowSums2` などは同じ Yulang 関数に対応する。
R の引数、型、欠損の伝播、属性、出力形状の全組合せを網羅した互換性検査ではない。

- [基本集計](README.md)では配列・二重リストに `std::bioc::matrix`、
  [遅延行列](sources.md)に `std::bioc::delayed`、[圧縮列](sparse.md)に `std::bioc::sparse` を使う。
  表にはメソッドの名前を示す。`a.row_means` と `row_means a`、`m.col_weighted_means w` と
  `sparse_col_weighted_means w m` のように関数でも呼べる。
- [累積値、差分、積、度数表とグループ平均](series.md)は `std::bioc::series` を追加する。
  [重み付き集計と選択](summaries.md)の添字は 0 始まり。
  `Ranks` の返す順位は 1 始まりである。
- [欠損](missing.md)を伴う場合は `std::bioc::missing` を使う。
  例えば `rowMeans(x, na.rm=TRUE)` に対して、観測値が 1 個以上ある各行の平均は
  `m.row_observed_means` で求める。通常の測定行列は有限な数値を扱う。

| R で行ごと | R で列ごと | Yulang で行ごと | Yulang で列ごと | 照合した条件・使い方 |
| --- | --- | --- | --- | --- |
| `rowAlls` | `colAlls` | `row_all` | `col_all` | すべて指定値に等しいか |
| `rowAnyNAs` | `colAnyNAs` | `row_any_missing` | `col_any_missing` | 明示した欠損位置が一つ以上あるか |
| `rowAnys` | `colAnys` | `row_any` | `col_any` | 指定値に等しい位置が一つ以上あるか |
| `rowAvgsPerColSet` | `colAvgsPerRowSet` | `row_set_means` | `col_set_means` | 指定した位置のグループごとの算術平均 |
| `rowCollapse` | `colCollapse` | `row_collapse` | `col_collapse` | 各行・列について指定した 1 か所を取り出す |
| `rowCounts` | `colCounts` | `row_counts` | `col_counts` | 指定値に等しい位置の個数 |
| `rowCummaxs` | `colCummaxs` | `row_cummaxs` | `col_cummaxs` | 累積最大値 |
| `rowCummins` | `colCummins` | `row_cummins` | `col_cummins` | 累積最小値 |
| `rowCumprods` | `colCumprods` | `row_cumprods` | `col_cumprods` | 累積積 |
| `rowCumsums` | `colCumsums` | `row_cumsums` | `col_cumsums` | 累積和 |
| `rowDiffs` | `colDiffs` | `row_diffs` | `col_diffs` | 正の幅で 1 回差を取る |
| `rowIQRDiffs` | `colIQRDiffs` | `row_iqr_diffs` | `col_iqr_diffs` | 隣接差分を繰り返して調整した四分位範囲 |
| `rowIQRs` | `colIQRs` | `row_iqrs` | `col_iqrs` | 四分位範囲 |
| `rowLogSumExps` | `colLogSumExps` | `row_log_sum_exps` | `col_log_sum_exps` | 指数和の対数 |
| `rowMadDiffs` | `colMadDiffs` | `row_mad_diffs` | `col_mad_diffs` | 隣接差分を繰り返して調整した MAD |
| `rowMads` | `colMads` | `row_mads` | `col_mads` | 絶対偏差の中央値の 1.4826 倍 |
| `rowMaxs` | `colMaxs` | `row_maxs` | `col_maxs` | 最大値 |
| `rowMeans` | `colMeans` | `row_means` | `col_means` | 算術平均 |
| `rowMeans2` | `colMeans2` | `row_means` | `col_means` | 算術平均 |
| `rowMedians` | `colMedians` | `row_medians` | `col_medians` | 中央値 |
| `rowMins` | `colMins` | `row_mins` | `col_mins` | 最小値 |
| `rowOrderStats` | `colOrderStats` | `row_order_stats` | `col_order_stats` | 小さい順に 0 から数えた位置の値 |
| `rowProds` | `colProds` | `row_prods` | `col_prods` | 積 |
| `rowQuantiles` | `colQuantiles` | `row_quantiles` | `col_quantiles` | type 7 の分位点 |
| `rowRanges` | `colRanges` | `row_ranges` | `col_ranges` | 最小値と最大値の組 |
| `rowRanks` | `colRanks` | `row_ranks` | `col_ranks` | 同順位は平均順位。入力の形を保つ |
| `rowSdDiffs` | `colSdDiffs` | `row_sd_diffs` | `col_sd_diffs` | 隣接差分を繰り返して調整した標準偏差 |
| `rowSds` | `colSds` | `row_sds` | `col_sds` | 標本標準偏差 |
| `rowSums` | `colSums` | `row_sums` | `col_sums` | 合計 |
| `rowSums2` | `colSums2` | `row_sums` | `col_sums` | 合計 |
| `rowTabulates` | `colTabulates` | `row_tabulates` | `col_tabulates` | 指定値の順に度数を求める |
| `rowVarDiffs` | `colVarDiffs` | `row_var_diffs` | `col_var_diffs` | 隣接差分を繰り返して調整した分散 |
| `rowVars` | `colVars` | `row_vars` | `col_vars` | 標本分散 |
| `rowWeightedMads` | `colWeightedMads` | `row_weighted_mads_r` | `col_weighted_mads_r` | matrixStats の補間で求めた MAD の 1.4826 倍 |
| `rowWeightedMeans` | `colWeightedMeans` | `row_weighted_means` | `col_weighted_means` | 非負の重み付き平均 |
| `rowWeightedMedians` | `colWeightedMedians` | `row_weighted_medians_r` | `col_weighted_medians_r` | matrixStats の補間。反復回数の場合は下記を参照 |
| `rowWeightedSds` | `colWeightedSds` | `row_frequency_sds` | `col_frequency_sds` | 整数の重みを反復回数とした標準偏差 |
| `rowWeightedVars` | `colWeightedVars` | `row_frequency_vars` | `col_frequency_vars` | 整数の重みを反復回数とした分散 |

## 重みの解釈

`WeightedVars` と `WeightedSds` は比較対象の分母 `W − 1` に合わせ、
正の整数の重みを使った。相対重みの補正 `W − Σwᵢ²/W` なら `row_weighted_vars` など、
母分散なら `row_weighted_pvars` などを選ぶ。`W` は重みの合計。

`WeightedMedians` と `WeightedMads` の欄は R 4.5.3 と matrixStats 1.6.0 に合わせた。
中央値からの絶対偏差にも同じ並べ替え規則を適用する。
同値を元の位置順に保つ場合は `row_weighted_medians`、`col_weighted_medians`、
`row_weighted_mads`、`col_weighted_mads` を使う。
[同値の順序と補間の照合](../../notes/verification/2026-12-23-weighted-median.md)を参照。

`sparseMatrixStats` 1.22.0 の `dgCMatrix` に対する整数の重みでは、
`row_frequency_medians`、`col_frequency_medians`、`row_frequency_mads`、`col_frequency_mads`
で照合した。どの格納形式でも補間と反復を明示的に選べる。
欠損位置を除いて同じ計算をするときは[観測値の重み付き集計](missing.md#重みを付けて観測値を集計する)を使う。
`row_observed_weighted_means` なら重みを元の列番号に対応させ、観測できた位置だけを平均する。

## 検査の範囲

[公開名の照合](../../tools/bioc/check_exports.py)は R が公開した名前と
この表の名前を比較し、対応するメソッドの定義があることを調べる。
[基本集計](../../tools/bioc/compare.py)、[圧縮列](../../tools/bioc/compare_sparse.py)、
[累積値・差分](../../tools/bioc/compare_series.py)、[欠損を含む表](../../tools/bioc/compare_missing.py)
では、合成データで各関数を実行して値を照合する。
検査した入力と比較条件は[集計の記録](../../notes/verification/2026-12-23-bioc-summaries.md)と
[欠損の記録](../../notes/verification/2026-12-23-bioc-missing.md)にまとめた。
