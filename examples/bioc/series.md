# 行・列の累積値、差分、度数表とグループ平均

`std::bioc::series` の `MatrixSeries` は二重リスト、配列、
[遅延行列](sources.md)、[圧縮列](sparse.md)で同じ名前を使う。
`m.row_diffs 2` と `row_diffs 2 m` は同じ結果を返す。
独自の `MatrixSource` は `as_delayed` で遅延行列にして渡す。

```yulang
use std::bioc::series::*
my x = [[1.0,3.0,2.0,0.0],[2.0,1.0,2.0,4.0]]
say: x.row_cumsums
say: x.col_cummaxs
say: x.row_prods
say: x.row_tabulates [2.0,0.0]
say: x.row_set_means [[0,1],[1,3],[0,0,1,1]]
```

```text
[[1.0, 4.0, 6.0, 6.0], [2.0, 3.0, 5.0, 9.0]]
[[1.0, 3.0, 2.0, 0.0], [2.0, 3.0, 2.0, 4.0]]
[0.0, 16.0]
[[1, 1], [2, 0]]
[[2.0, 1.5, 2.0], [1.5, 2.5, 1.5]]
```

## 順番と形

入力を `n` 行 `p` 列とする。`row_` は各行の左から右、`col_` は各列の上から下に進む。
次の累積値は入力と同じ形の二重リストを返す。積だけを求める場合は、行ごとなら `n` 個、
列ごとなら `p` 個の値を返す。

| 行 | 列 | 計算 |
| --- | --- | --- |
| `row_cumsums` | `col_cumsums` | 累積和 |
| `row_cumprods` | `col_cumprods` | 累積積 |
| `row_cummins` | `col_cummins` | その位置までの最小値 |
| `row_cummaxs` | `col_cummaxs` | その位置までの最大値 |
| `row_prods` | `col_prods` | 軸全体の積。要素数 0 の積は 1 |

`row_prods` と `col_prods` は 2 のべき乗を分けて保持する。
例えば `[1e308,1e308,1e-308,1e-308]` の積は約 1 になる。
`row_cumprods` と `col_cumprods` は各段階を binary64 で掛けるので、
途中で範囲を超えると無限大が後続の値に影響する。
[累積関数の R リファレンス](https://search.r-project.org/CRAN/refmans/matrixStats/html/rowCumsums.html)
と[積の R リファレンス](https://search.r-project.org/CRAN/refmans/matrixStats/html/rowProds.html)も参照。

## 離れた 2 点の差と、隣接差分の繰り返し

平方数の列で、2 つ先の値との差は 4、8、12 と増える。
隣接差分を 2 回取ると 2、2、2 なので、2 階差分の標準偏差は 0 になる。

```yulang
use std::bioc::series::*
use std::bioc::sparse::*
my x = [[0.0,1.0,4.0,9.0,16.0]]
my m = sparsify x
say: x.row_diffs 2
say: (x.row_diffs 1).row_diffs 1
say: m.row_sd_diffs 2
say: (m.sparse_row_diffs 2).values
say: (m.sparse_row_diffs 2).col_ptr
```

```text
[[4.0, 8.0, 12.0]]
[[2.0, 2.0, 2.0]]
[0.0]
[4.0, 8.0, 12.0]
[0, 1, 2, 3]
```

- `row_diffs lag` と `col_diffs lag` は幅 `lag` の差 `x[i+lag] − x[i]` を返す。
  幅は正の整数。対象の軸の長さが `lag` 以下なら、その軸の出力の長さは 0 になる。
  [R の rowDiffs](https://search.r-project.org/CRAN/refmans/matrixStats/html/rowDiffs.html) の
  `lag` に対応する。
- `SparseDifferences` の `sparse_row_diffs lag` と `sparse_col_diffs lag` は
  圧縮列を受け取り、差が 0 の位置を省いた圧縮列を返す。
  同じ位置に来る項を併合するので、列を縦に展開する必要がない。
  差が有限でないと圧縮列には保存できず、エラーになる。通常の差は binary64 の減算結果を返す。

次の `order` は幅 1 の差分を取る回数であり、0 は元の値を使う。
差分後に分散と標準偏差では 2 個以上、ほかは 1 個以上の値が必要。
[R の varDiff など](https://search.r-project.org/CRAN/refmans/matrixStats/html/varDiff.html)
と同じく、差分後のばらつきを次のように調整する。

| 行 | 列 | `k = order` の計算 |
| --- | --- | --- |
| `row_var_diffs` | `col_var_diffs` | 標本分散を 2^k で割る |
| `row_sd_diffs` | `col_sd_diffs` | 標本標準偏差を √(2^k) で割る |
| `row_iqr_diffs` | `col_iqr_diffs` | 四分位範囲を √(2^k) で割る |
| `row_mad_diffs` | `col_mad_diffs` | 絶対偏差の中央値の 1.4826 倍を √(2^k) で割る |

圧縮列のばらつきは差分の各段階も圧縮列で持つ。行ごとの集計には一度転置を作る。
通常の `row_diffs`、`col_diffs` と累積値は入力が疎でも密な結果を作る。

## 値ごとの個数と指定した位置の平均

```yulang
use std::bioc::series::*
use std::bioc::delayed::*
my m = delayed 3 4: \i j -> 10.0*i+j
say: m.col_set_means [[0,2],[0,1,1,2]]
say: m.col_set_sums [[0,2],[0,1,1,2]]
say: m.col_tabulates [0.0,3.0,21.0]
```

```text
[[10.0, 11.0, 12.0, 13.0], [10.0, 11.0, 12.0, 13.0]]
[[20.0, 22.0, 24.0, 26.0], [40.0, 44.0, 48.0, 52.0]]
[[1, 0, 0], [0, 0, 1], [0, 0, 0], [0, 1, 0]]
```

- `row_tabulates targets` は `n` 行、`col_tabulates targets` は `p` 行の
  [度数表](https://search.r-project.org/CRAN/refmans/matrixStats/html/rowTabulates.html)を返す。
  出力の列は指定した有限値の順。値を重複して指定すると同じ個数の列を繰り返す。
  圧縮列で保存を省いた 0 も数える。
- `row_set_means groups` は指定した列のグループごとに平均を取り、`n` 行 × グループ数の表を返す。
  `col_set_means groups` は行をグループ化し、グループ数 × `p` 列の表を返す。
  添字は 0 始まり。各組の長さは異なってよい。重複した位置はその回数だけ加える。
  グループ数は 0 でもよいが、各組には少なくとも 1 個の位置が必要。
  遅延行列ではその位置だけを読む。
  [MatrixGenerics の rowAvgsPerColSet と colAvgsPerRowSet](https://www.bioconductor.org/packages/release/bioc/manuals/MatrixGenerics/man/MatrixGenerics.pdf#page=7)
  のうち算術平均の場合に対応する。
- `row_set_sums` と `col_set_sums` は同じ添字で合計を求める。位置を手で指定する代わりに、
  [注釈の値でまとめる](annotations.md#注釈の値で測定をまとめる)こともできる。

[数値の照合と制限](../../notes/verification/2026-12-23-bioc-summaries.md)、
[重み付き集計と選択](summaries.md)も参照。
