# 行・列の選択と重み付き集計

数値の二重リスト、`array (array float)`、[遅延行列](sources.md)、
[圧縮列](sparse.md)に同じメソッドを使える。
行ごとなら `row_`、列ごとなら `col_` で始める。

```yulang
use std::bioc::matrix::*
use std::bioc::delayed::*
use std::bioc::sparse::*

my xs = [[0.0,0.0,10.0],[2.0,2.0,2.0]]
my m = sparsify xs
my w = [2.0,1.0,5.0]
say: xs.row_weighted_medians w
say: (delayed_rows xs).row_weighted_medians w
say: m.row_weighted_medians w
say: m.row_frequency_medians [2,1,5]
say: m.row_collapse [2,0]
say: m.col_order_stats 0
say: m.row_any 0.0
say: m.row_all 2.0
```

```text
[5.0, 2.0]
[5.0, 2.0]
[5.0, 2.0]
[10.0, 2.0]
[10.0, 2.0]
[0.0, 0.0, 2.0]
[true, false]
[false, true]
```

## 関数とメソッド

`std::bioc::matrix` の関数では `row_weighted_vars ws values` のようにデータを最後に置く。
`MatrixSummaries` を通じて `values.row_weighted_vars ws` とも書ける。
`ws` は有限な非負の重み、`ns` は非負の整数の反復回数。`W` はそれぞれの総和。
行ごとの集計には列数だけ、列ごとの集計には行数だけ渡す。

| 行ごと | 列ごと | 返す値 |
| --- | --- | --- |
| `row_weighted_means ws` | `col_weighted_means ws` | 重み付き平均。積和を整数で計算して `W` で割る |
| `row_weighted_vars ws` | `col_weighted_vars ws` | 相対重みで補正した分散。分母は `W − Σwᵢ²/W` |
| `row_weighted_sds ws` | `col_weighted_sds ws` | 同じ補正の標準偏差 |
| `row_weighted_pvars ws` | `col_weighted_pvars ws` | 分母を `W` とする母分散 |
| `row_weighted_psds ws` | `col_weighted_psds ws` | 同じ重みの母標準偏差 |
| `row_frequency_vars ns` | `col_frequency_vars ns` | 反復回数を使う標本分散。分母は `W − 1` |
| `row_frequency_sds ns` | `col_frequency_sds ns` | 反復した列の標準偏差 |
| `row_weighted_medians ws` | `col_weighted_medians ws` | 重みの区間の中心間を線形補間した中央値 |
| `row_weighted_mads ws` | `col_weighted_mads ws` | 上と同じ補間で求めた MAD の 1.4826 倍 |
| `row_weighted_medians_r ws` | `col_weighted_medians_r ws` | R 4.5.3 と matrixStats 1.6.0 の順で補間した中央値 |
| `row_weighted_medians_with rule ws` | `col_weighted_medians_with rule ws` | 補間を行わず、境界にある 2 値を `rule` で処理した中央値 |
| `row_weighted_mads_r ws` | `col_weighted_mads_r ws` | R と同じ順で絶対偏差も並べ替えた MAD の 1.4826 倍 |
| `row_frequency_medians ns` | `col_frequency_medians ns` | 反復した列の中央値 |
| `row_frequency_mads ns` | `col_frequency_mads ns` | 反復した列の MAD の 1.4826 倍 |
| `row_any x` | `col_any x` | 値が一つでも `x` に等しいか |
| `row_all x` | `col_all x` | 全要素が `x` に等しいか |
| `row_order_stats k` | `col_order_stats k` | 小さい順に 0 から数えて位置 `k` の値 |
| `row_collapse ids` | `col_collapse ids` | 各行または各列から一つずつ取得 |

補正を伴う相対重みの分散と標準偏差は正の重みが 2 個以上、
反復回数による分散と標準偏差は総和が 2 以上必要。母分散、母標準偏差、中央値と MAD は
総和が正なら計算できる。重みが 0 の位置でも入力値は有限なものを使う。
平均は重みを先に 1 に正規化すると、丸めによって表の格納形式ごとに差が出ることがある。
ここでの行列の平均は共通の単位で積と和を計算し、最後の比を浮動小数点数で返す。
[ベクトルの関数と分母の説明](../stats/covariance.md#重み付き中央値と-mad)も参照。

`row_collapse ids` は各行で読む **列位置** を行数だけ渡す。
`col_collapse ids` は各列で読む **行位置** を列数だけ渡す。位置はすべて 0 始まり。
遅延行列ではそれらの位置だけを読む。`order_stats` の `k` は 0 以上で
集計する長さより小さくする。空の軸について、存在判定は偽、全称判定は真。

## 圧縮列のまま集計する

`std::bioc::sparse` の関数名を次に示す。たとえば `sparse_col_order_stats 1 m` は
`m.col_order_stats 1` と同じ。列ごとの重み付き集計は、重みの情報を列間で共有し、
位置と値の配列から非ゼロだけを読む。行ごとの集計では圧縮列の転置を使う。
`row_collapse` と `col_collapse` は各対象列の行位置を二分探索する。

| 行ごと | 列ごと |
| --- | --- |
| `sparse_row_weighted_means` | `sparse_col_weighted_means` |
| `sparse_row_weighted_vars` | `sparse_col_weighted_vars` |
| `sparse_row_weighted_sds` | `sparse_col_weighted_sds` |
| `sparse_row_weighted_pvars` | `sparse_col_weighted_pvars` |
| `sparse_row_weighted_psds` | `sparse_col_weighted_psds` |
| `sparse_row_frequency_vars` | `sparse_col_frequency_vars` |
| `sparse_row_frequency_sds` | `sparse_col_frequency_sds` |
| `sparse_row_weighted_medians` | `sparse_col_weighted_medians` |
| `sparse_row_weighted_mads` | `sparse_col_weighted_mads` |
| `sparse_row_weighted_medians_r` | `sparse_col_weighted_medians_r` |
| `sparse_row_weighted_medians_with` | `sparse_col_weighted_medians_with` |
| `sparse_row_weighted_mads_r` | `sparse_col_weighted_mads_r` |
| `sparse_row_frequency_medians` | `sparse_col_frequency_medians` |
| `sparse_row_frequency_mads` | `sparse_col_frequency_mads` |
| `sparse_row_any` | `sparse_col_any` |
| `sparse_row_all` | `sparse_col_all` |
| `sparse_row_order_stats` | `sparse_col_order_stats` |
| `sparse_row_collapse` | `sparse_col_collapse` |

既定の重み付き中央値では、値がゼロの区間も計算に入る。正の重みの合計と区間の両端の重みを使い、
各列にゼロの並びを作る処理を省く。絶対偏差を求めるときは、ゼロに対応する偏差と同じ値になった
測定点もこの区間に含める。

`_r` を付けた関数だけは、重みが正の位置について暗黙のゼロを復元し、
一行または一列ずつ並べ替える。同値の順序が列全体の配置に依存するためである。
転置とは別に、並べ替えに使う配列の長さは集計する軸の長さに比例する。

複数の値についてまとめて数える方法と、指定した位置の組ごとに平均を取る例は
[度数表とグループ平均](series.md#値ごとの個数と指定した位置の平均)を参照。

## R と照合するとき

[MatrixGenerics](https://www.bioconductor.org/packages/release/bioc/manuals/MatrixGenerics/man/MatrixGenerics.pdf)
の関数との[照合記録](../../notes/verification/2026-12-23-bioc-summaries.md)に条件を示した。

- R の [`rowOrderStats`](https://search.r-project.org/CRAN/refmans/matrixStats/html/rowOrderStats.html)
  の `which=1` が Yulang の `row_order_stats 0` に当たる。
- [`rowWeightedVars`](https://search.r-project.org/CRAN/refmans/matrixStats/html/weightedVar.html)
  の分母は `W − 1`。非負の整数で正の重みが 2 個以上ある場合は `row_frequency_vars` と照合した。
- `matrixStats` 1.6.0 の [`weightedMedian`](https://search.r-project.org/CRAN/refmans/matrixStats/html/weightedMedian.html)
  を R 4.5.3 で実行した結果と照合するには `row_weighted_medians_r` を使う。
  `row_weighted_medians` は同じ値を元の位置順に扱う。
  [異なる重みを付けた例](../stats/covariance.md#同値の順序を-r-の-matrixstats-に合わせる)で両者を比較できる。
  `sparseMatrixStats` 1.22.0 で照合した整数の重みには `row_frequency_medians` を使った。
  Yulang では保存形式によって補間規則を切り替えない。
- `ties` を指定する場合は `use std::stats::weights::*` で[境界の選び方](../stats/covariance.md#補間せずに境界の選び方を指定する)
  を読み込む。例えば `m.row_weighted_medians_with tie_max ws` は大きい方を選ぶ。
  `_r` と `_with` は疎行列の暗黙の 0 にも位置を割り当て、一度に 1 行または 1 列を並べ替える。
